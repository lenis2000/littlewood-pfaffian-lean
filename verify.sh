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
import re
modules = {path.stem: path for path in Path('Littlewood').glob('*.lean')}
modules[''] = Path('Littlewood.lean')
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
    for dep in re.findall(r'^import Littlewood\.(\w+)', src, re.M):
        check(dep)
check('')
missing = set(modules) - seen
if missing:
    raise SystemExit(f'Modules outside the audit: {sorted(missing)}')
print(f'All {len(seen)-1} modules are reachable from Littlewood.lean')
PY
lake --wfail build
python3 - "$@" <<'PY'
import hashlib
from pathlib import Path
import re
import subprocess
import sys

readme = Path('README.md').read_text(encoding='utf-8')
rows = re.findall(r'^\| `([^`]+:[^`]+)` \| (.*) \|$', readme, re.M)
labels = {label for label, _ in rows}
omitted = set(re.findall(r'^- `(rem:[^`]+)`$', readme, re.M))
if labels & omitted:
    raise SystemExit('A label is both indexed and listed as not formalized')
if not rows or len(rows) != len(labels):
    raise SystemExit('Missing or duplicate index entries')
names = set()
for label, cell in rows:
    entries = re.findall(r'`((?:LW|Littlewood)\.[\w.]+)`', cell)
    if not entries or cell != ', '.join('`' + entry + '`' for entry in entries):
        raise SystemExit('Bad declaration list for ' + label)
    names.update(entries)
checks = 'import Littlewood\n' + ''.join('#check @' + name + '\n' for name in sorted(names))
result = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=checks,
                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if result.returncode:
    print(result.stdout)
    raise SystemExit('Lean could not resolve the result index')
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
    listed = labels | omitted
    if listed != found or len(statements) != len(found):
        raise SystemExit(f'Check the manuscript labels. Missing {found-listed}, extra {listed-found}')
    if digest not in readme:
        raise SystemExit('The source differs from the reference manuscript')
    print(f'Manuscript labels match, {len(omitted)} remarks not formalized. SHA-256 {digest}')
PY
python3 -E finite_split.py
