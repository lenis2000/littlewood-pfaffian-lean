#!/bin/sh
# Run all checks from any directory. The local toolchain is optional.
set -eu
if [ "$#" -gt 1 ]; then
  echo "Usage $0 [path/to/main.tex]" >&2
  exit 2
fi
case "${1:-}" in
  ""|/*) ;;
  *) set -- "$PWD/$1" ;;
esac
cd "$(dirname "$0")"
if [ -x "$PWD/.lean/bin/lake" ]; then
  PATH="$PWD/.lean/bin:$PATH"
  export PATH
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
python3 - <<'PY'
from pathlib import Path
import json
import re
modules = {path.stem: path for path in Path('Littlewood').glob('*.lean')}
modules[''] = Path('Littlewood.lean')
for path in [*modules.values(), Path('Solution.lean'), Path('Challenge.lean')]:
    src = path.read_text()
    if not src.startswith('module\n') or len(src.splitlines()) > 10000:
        raise SystemExit(f'Invalid module header or excessive length in {path}')
challenge = Path('Challenge.lean').read_text()
solution = Path('Solution.lean').read_text()
config = json.loads(Path('comparator.json').read_text())
if len(challenge.splitlines()) > 1000 or len(challenge.encode()) > 100 * 1024:
    raise SystemExit('Challenge exceeds the Palomar limits')
if not challenge.startswith(modules['Interface'].read_text().rstrip() + '\n'):
    raise SystemExit('Challenge definitions differ from Littlewood.Interface')
if re.search(r'^\s*(?:public )?(?:meta )?import (?!Mathlib\.)', challenge, re.M):
    raise SystemExit('Unexpected Challenge import')
headers = re.compile(r'^theorem (\w+) (.*?) := by\n', re.S | re.M)
claims = headers.findall(challenge)
if not claims or claims != headers.findall(solution):
    raise SystemExit('Challenge and Solution theorem headers differ')
if (config['theorem_names'] != ['LittlewoodPfaffian.' + n for n, _ in claims]
        or config['challenge_module'] != 'Challenge' or config['solution_module'] != 'Solution'
        or config.get('definition_names') or len(claims) != 4
        or set(config['permitted_axioms']) != {'propext', 'Classical.choice', 'Quot.sound'}):
    raise SystemExit('Unexpected Comparator configuration')
print(f'Challenge and Solution agree on {len(claims)} theorem headers and the shared definitions')
seen = set()
def check(module):
    if module in seen:
        return
    seen.add(module)
    path = modules[module]
    src = path.read_text()
    for line, text in enumerate(src.splitlines(), start=1):
        if re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|opaque)\b',text) and not text.lstrip().startswith(('--', '/-')):
            raise SystemExit(f'Unchecked declaration or tactic in {path} at {line}')
    for dep in re.findall(r'^(?:public )?import Littlewood\.(\w+)', src, re.M):
        check(dep)
check('')
missing = set(modules) - seen
if missing:
    raise SystemExit(f'Modules outside the audit: {sorted(missing)}')
print(f'All {len(seen)-1} modules are reachable from Littlewood.lean')
modules['Solution'] = Path('Solution.lean')
check('Solution')
PY
lake --wfail build Littlewood Solution
# The four deliberate proof holes belong only to the independent Challenge.
lake build Challenge
# Identical text can still elaborate differently in two import environments.
lake env lean --stdin <<'LEAN'
import Lean
open Lean
#eval show IO Unit from do
  let challenge ← importModules #[{module := `Challenge}] {} 0
  let solution ← importModules #[{module := `Solution}] {} 0
  for n in [`LittlewoodPfaffian.four_expanded, `LittlewoodPfaffian.uniform_expanded,
      `LittlewoodPfaffian.bounded_expanded, `LittlewoodPfaffian.bounded_uniform_expanded] do
    let some lhs := challenge.find? n | throw (IO.userError s!"Challenge lacks {n}")
    let some rhs := solution.find? n | throw (IO.userError s!"Solution lacks {n}")
    unless lhs.type == rhs.type do throw (IO.userError s!"Different types for {n}")
    IO.println s!"Matched elaborated statement {n}"
LEAN
python3 - "$@" <<'PY'
import hashlib
from pathlib import Path
import re
import subprocess
import sys

readme = Path('README.md').read_text(encoding='utf-8')
rows = re.findall(r'^\| `([^`]+:[^`]+)` \| (.*) \|$', readme, re.M)
labels = {label for label, _ in rows}
if not rows or len(rows) != len(labels):
    raise SystemExit('Missing or duplicate index entries')
names = set()
for label, cell in rows:
    entries = re.findall(r'`((?:LW|Littlewood)\.[\w.]+)`', cell)
    if not entries or cell != ', '.join('`' + entry + '`' for entry in entries):
        raise SystemExit('Bad declaration list for ' + label)
    names.update(entries)
checks = 'import Littlewood\nimport Solution\nrun_cmd Littlewood.audit\n'
checks += ''.join('#check @' + name + '\n' for name in sorted(names))
result = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=checks,
                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if result.returncode:
    print(result.stdout)
    raise SystemExit('Lean audit or result index resolution failed')
print(next(line for line in result.stdout.splitlines() if line.startswith('Audited ')))
print(f'Index checked for {len(labels)} labeled results and {len(names)} Lean declarations')
if len(sys.argv) > 1:
    data = Path(sys.argv[1]).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    statements = re.findall(r'\\begin\{(theorem|corollary|lemma|proposition|remark)\}(.*?)\\end\{\1\}',
                            data.decode('utf-8'), re.S)
    found = set()
    for env, body in statements:
        match = re.search(r'\\label\{([^}]+)\}', body)
        if not match:
            raise SystemExit('Unlabeled ' + env)
        found.add(match.group(1))
    if labels != found or len(statements) != len(found):
        raise SystemExit(f'Check the manuscript labels. Missing {found-labels}, extra {labels-found}')
    if digest not in readme:
        raise SystemExit('The source differs from the reference manuscript')
    print(f'Manuscript labels match. SHA-256 {digest}')
PY
python3 -E finite_split.py
