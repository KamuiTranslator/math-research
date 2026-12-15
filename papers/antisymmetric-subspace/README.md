# Rigidity and local stability of the antisymmetric subspace

Kamui Translator · S92-R3 · Archive S92-R3.1 · Proof-link edition 2026-12-16.3

The PDF and its LaTeX source accompany 33 Lean modules. The article presents proofs of Conjectures 12 and 13 of [Song and Chen](https://arxiv.org/pdf/2508.11308v2#page=7) and a sharp dimension exponent for the local stability constant. This release records a verification of the formal statements. External peer review and publication priority have not been established.

## Proof guide

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1 | SC92.conjecture13 in Equality92.lean | Rank m(m−1)/2, m ≥ 2, on two equal factors. The Schmidt hypothesis uses the equivalent homogeneous product-overlap inequality. The conclusion identifies the range after a local unitary with the skew tensors. |
| Theorem 2 | SC92.conjecture12 in Equality92.lean | Strict negativity bound for trace-one indecomposable block-positive operators on two equal factors. |
| Theorem 3 | SC92.stability in Paper92.lean | For m ≥ 8 the infimum of admissible local constants lies between m√m/(2048 C) and 2m√m. C must be a positive constant in the stated four-linear estimate. |
| Proposition 4 and Lemma 5 | SC92.rigidity_of_marc and SC89.cancellation | Both compression averages and the equality argument. |
| Lemmas 6 and 7 | SC92.nearest_normal, SC92.off_bound, SC92.cost_eq, SC92.moment | Normal coordinates, compressed costs, fourth and sixth moments. |
| Lemmas 8 and 9 | SC92.orbit_quad, SC92.curve, SC92.depart, SC92.test_local | Orbit displacement and projection curves. |
| Theorem 3, last steps | SC92.mask_large, SC92.mask_small, SC92.lower, SC92.upper, SC92.valid_iff | Disjoint supports, product bounds, local comparison and reduction to a nearest orbit point. |

The statements quantify over arbitrary dimensions. The Lean proofs do not use numerical sampling. The Hilbert–Schmidt norm uses the ordinary trace. In [QLib92.lean](QLib92.lean#L23) the rank of a projection is expressed by its trace. In Paper92.lean, distance and localConstant are infima. The predicate excess P e means e is any nonnegative upper bound on the excess defined by equation (2). For L ≥ 0 this gives exactly the comparison in equation (3).

## Literature inputs

* Marc92.lean defines Marciniak. Theorems 1 and 2 use Theorem 2.2 of [Marciniak](https://arxiv.org/pdf/0812.2311v3#page=9) on positive linear maps sending rank-one projections to operators of rank at most one.
* Wick92.lean defines Wick. The upper bound in Theorem 3 uses the order-two and order-three moments realized by a finite weighted complex projective design. See Corollary 3.2 of [Roy and Scott](https://arxiv.org/pdf/quant-ph/0703025v2#page=6). Fixing a unit representative of each line defines a finite average on every function.
* KSZ92.lean defines KSZ. The lower bound uses Proposition 2.3 of [Albuquerque and Rezende](https://arxiv.org/pdf/1710.09711v6#page=4) with four complex Euclidean factors. The specialization C = 16√(24 log 17) is given in the paper.

These inputs remain explicit arguments. Lean checks all three main conclusions from the displayed hypotheses. The axioms report for the four declarations printed in Paper92.lean lists only propext, Classical.choice and Quot.sound. It does not prove the input theorems. The interpretation of standard mathematical definitions in the manuscript and the citations are checked by reading.

## Reproduction

Use Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and a built Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679 with its dependencies. In that checkout, with Bash and Python 3 available, run the following command using the absolute path of the extracted script.

    lake env bash /absolute/path/to/antisymmetric-subspace/verify.sh

The script checks SHA256SUMS and the toolchain, creates a new build directory, compiles each file in order.txt, and invokes leanchecker on every module and again with --fresh on Paper92. The package contains sources and original logs. Compiled objects are regenerated. No network or authentication settings are included. To typeset the manuscript, run pdflatex on antisymmetric-subspace.tex three times.

## Recorded verification

The build ran on Linux x86-64. The original clean build compiled 33 modules and had no errors. Four unused simp argument warnings and two deprecated if_neg warnings remain. The per-module replay and the fresh replay of Paper92 both returned zero. evidence/Equality92.log and evidence/Paper92.log contain the explicit statements and axiom reports. The replayA files describe the 33-module replay. The kernel files describe the fresh replay. Timestamps carry their UTC offset.

files.json and evidence/*.pass record SHA-256 digests of the source, compiled object and log for each original module. Those object digests refer to the recorded run only. SHA256SUMS covers the distributed files except itself.

