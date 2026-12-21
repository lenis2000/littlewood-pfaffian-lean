# A Pfaffian Littlewood identity in Lean 4

This project proves the formal and bounded identities for every alphabet size and proves both results of the analytic appendix. The [result index](#result-index) matches each labeled theorem, corollary, proposition, lemma and mathematical remark in the manuscript to Lean declarations. The entries use the manuscript's stable source labels.

## Palomar statements

[Challenge.lean](Challenge.lean) states the four-parameter and uniform identities and their bounded counterparts. It imports only Mathlib. Each statement has a deliberate proof placeholder. All definitions, including both parities of the Pfaffian and the coefficientwise limit, are explicit.

[Solution.lean](Solution.lean) proves the same statements from the corresponding `LW.Generic` theorems. [Interface.lean](Littlewood/Interface.lean) reproduces the definitions in the Challenge so the proof never imports the Challenge. [comparator.json](comparator.json) selects the four theorems. All other results in the index are checked by the library build and axiom audit.

[formalization.yaml](formalization.yaml) records the source, authorship and review history. Leonid Petrov is responsible for the formalization. OpenAI Codex wrote the Lean code and performed the reported review.

## Verification

Use Lean 4.37.1, the pinned Mathlib v4.37.1 and Python 3.8 or newer. From a fresh checkout, fetch the prebuilt dependencies and run the checks.

```sh
export LEAN_NUM_THREADS=3
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' Littlewood/*.lean Challenge.lean Solution.lean | sort -u)
./verify.sh
```

The verifier checks the Challenge definitions, statement headers and Comparator names, builds the library and Solution with warnings treated as errors, and builds the Challenge separately. It then loads the two environments independently and compares the elaborated theorem types. Only the four Challenge proofs should generate warnings. The optional command `./verify.sh /path/to/main.tex` also checks every statement label and the manuscript fingerprint. It reads the manuscript without changing it. See the [verification transcript](CHECKS.txt).

[Littlewood.lean](Littlewood.lean) checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. The verifier repeats the audit with private declarations and the Solution in scope. It also checks every declaration in the index and runs [exact rational tests](finite_split.py) of 300 finite identities and 70 node reductions.

For a separate sandboxed comparison on Linux with bubblewrap installed, run `lake comparator --config comparator.json`. Palomar performs its own verification with additional kernels. See the [Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

## Result index

Open [Spec.lean](Littlewood/Spec.lean) for the explicit permutation sums and both Pfaffian parities. [Generic.lean](Littlewood/Generic.lean) constructs independent indeterminates over the rationals and proves the necessary nonvanishing conditions. The four main declarations ending in `_expanded` take only natural numbers as inputs.

| Manuscript label | Lean declarations |
| --- | --- |
| `thm:four` | `LW.Generic.four_expanded`, `LW.signature_four` |
| `cor:uniform` | `LW.Generic.uniform_expanded`, `LW.signature_uniform` |
| `lem:Hrec` | `LW.H_rec_initial`, `LW.H_rec` |
| `lem:zeropart` | `LW.zeropart_empty`, `LW.zeropart`, `LW.colshift` |
| `lem:dshift` | `LW.dshift`, `LW.border_node`, `LW.bulk_node`, `LW.bulk_shift` |
| `lem:boundaries` | `LW.d_uniform`, `LW.d_zerofree`, `LW.num_uniform`, `LW.num_zerofree`, `LW.border_uniform`, `LW.border_zerofree` |
| `lem:degrees` | `LW.series_degrees`, `LW.joint_defect` |
| `lem:reduction` | `LW.clearedCut_node`, `LW.infinite_reduction` |
| `cor:main` | `LW.Generic.main`, `LW.formal_main`, `LW.L_main` |
| `lem:slice` | `LW.d_theta_one`, `LW.d_theta_rec` |
| `lem:Hone` | `LW.H_one_even`, `LW.H_one_odd` |
| `thm:special-gav` | `LW.Generic.gav_even`, `LW.Generic.gav_odd`, `LW.formal_gav_even`, `LW.formal_gav_odd`, `LW.d_gav_even`, `LW.d_gav_odd`, `LW.num_gav`, `LW.border_gav` |
| `lem:Hends` | `LW.H_at_zero`, `LW.H_neg` |
| `thm:special-fg` | `LW.Generic.fg`, `LW.Generic.product`, `LW.formal_fg`, `LW.d_fg`, `LW.num_fg`, `LW.border_fg`, `LW.formal_product`, `LW.Q_zero` |
| `lem:shuffle` | `LW.ShuffleGroup`, `LW.shInv_mul`, `LW.mul_shInv`, `Littlewood.sh_assoc`, `Littlewood.twist_sh`, `LW.sharp_sh`, `LW.sharp_sharp` |
| `thm:bounded` | `LW.Generic.bounded_expanded`, `LW.spin_bounded` |
| `cor:bounded-uniform` | `LW.Generic.bounded_uniform_expanded`, `LW.Generic.bounded_symmetry` |
| `rem:bounded-robbins` | `LW.Generic.robbins_expanded`, `LW.Generic.robbins_neg_one_expanded`, `LW.Generic.robbins_unbounded`, `LW.Generic.robbins_unbounded_neg_one` |
| `rem:bounded-tail` | `LW.taper`, `LW.bounded_left`, `LW.tail_counterexample` |
| `prop:analytic` | `LW.Holo.eventually_constant`, `LW.Holo.eventualDomain_iff` |
| `cor:analytic` | `LW.Holo.arbitrary_columns`, `LW.Holo.fixedDomain_iff_extended_limsup` |

The first input of each main declaration is the alphabet size. In the formal identities the second input counts the free columns after column zero, so the prefix has length one more. In the two-boundary identity the second input counts the inner columns, so the maximum part is one more. In the uniform bounded identity the second input is the maximum part itself, including zero.

## Proofs and conventions

**Formal sums.** [SignatureIdentity.lean](Littlewood/SignatureIdentity.lean) identifies the Pfaffian with a sum over decreasing signatures. Each signature has one spin series and one scalar weight compatible with every cutoff containing it. [InfiniteSum.lean](Littlewood/InfiniteSum.lean) proves that each coefficient is a finite sum for arbitrary scalar weights. The sharper bound in `LW.formal_order_sharp` covers the empty prefix. [SeriesLimit.lean](Littlewood/SeriesLimit.lean) expresses convergence by exact stabilization of coefficients. [FreeCoordinates.lean](Littlewood/FreeCoordinates.lean) handles both s = 0 and qs² = 1.

**Interpolation.** [FiniteSplit.lean](Littlewood/FiniteSplit.lean) proves the one-column identity by the interpolation in the manuscript’s second proof. For the formal limit, [UniformTail.lean](Littlewood/UniformTail.lean) proves the bounded identity with a uniform right boundary directly. [Cleared.lean](Littlewood/Cleared.lean) clears a common denominator and [SeriesLimit.lean](Littlewood/SeriesLimit.lean) cancels it coefficientwise. For the analytic identities, [Contraction.lean](Littlewood/Contraction.lean) uses the forward remainder in shuffle form to identify the limit at regular points. The manuscript’s first proof interpolates the infinite defect. [DefectRing.lean](Littlewood/DefectRing.lean) proves the degree bounds on the two sides over the power series ring and deduces the joint defect bound from the identity already established. [Defect.lean](Littlewood/Defect.lean) proves the reduction at a distinguished letter, placed first in the list. The formal reduction uses the unit hypotheses for the shifted boundary and for its denominator.

**Specializations.** [GenericSpecial.lean](Littlewood/GenericSpecial.lean) gives versions with independent parameters. In the Fischer–Gangl specialization the variable named `.q` represents a, and the spin base is a². The variable `.delta` represents γ or θ according to the specialization. [GeneratingProduct.lean](Littlewood/GeneratingProduct.lean) interprets the infinite q-products coefficientwise. The first n factors give every coefficient of q-degree below n. [Rogers.lean](Littlewood/Rogers.lean) checks the affine change of parameters and the ultraspherical Fourier formula. [HallLittlewood.lean](Littlewood/HallLittlewood.lean) recovers the zero-spin permutation normalization and Warnaar's product. [Sign.lean](Littlewood/Sign.lean) proves the real nonnegativity criterion. The odd Pfaffian has its border first.

**Bounded sums.** [Group.lean](Littlewood/Group.lean) constructs the shuffle group. [Bounded.lean](Littlewood/Bounded.lean) cancels the inner columns using the forward and reflected identities. [RobbinsExpanded.lean](Littlewood/RobbinsExpanded.lean) sums over increasing bottom rows and gives both bounded and coefficientwise unbounded formulas, including the specialization at w = −1. The proof continues the identity in w before specializing, so the q-factorial denominators need never be evaluated at a root of unity.

**Analytic extension.** [Appendix.lean](Littlewood/Appendix.lean) packages the conclusions in `LW.Holo.Identity`. The fields give holomorphic summands, agreement with the permutation formula at distinct letters, unconditional sums over signatures, absolute local uniform convergence, and a locally summable geometric majorant. For an arbitrary fixed sequence the parameters q, ζ, δ, ε and the letters vary jointly. For an eventually constant sequence the finite prefix and tail spin vary as well. The extended limsup formulation permits unbounded columns.

[HoloTerms.lean](Littlewood/HoloTerms.lean) constructs regular representatives by a moment recurrence. [HoloBounds.lean](Littlewood/HoloBounds.lean) controls the entire weighted absolute sum on a small complex circle and transfers the bound to its centre. [Removal.lean](Littlewood/Removal.lean) proves that regular points approach every point of the domain and that the Pfaffian has a unique holomorphic extension there. The identity at a singularity uses this extension.

## Scope

The comparison between the manuscript and the Lean statements is a mathematical reading of both texts. The optional label check detects missing entries or a changed manuscript. Lean checks the definitions and proofs in this project. Bibliographic attributions, priority, and the contents of external papers are outside the formalization.

Reference manuscript SHA-256 `29bb1be14ba20430b35e7d426bab92c6e60b0ef8192d97d5192bcdfd9a7d7d3d`.
