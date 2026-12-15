# A Hamming distance criterion for rank-two positivity at the Werner endpoint

Kamui Translator · Paper 002 · Manuscript W2-R2 · Archive W2-R2.1 · Proof-link edition 2026-12-16.3

[Read the paper](werner-endpoint.pdf) · [LaTeX source](werner-endpoint.tex) · [Main statements](evidence/Paper94.log) · [Rank-three examples](evidence/Witness94.log)

## Result

For any finite number of tensor factors, a 2-frameproof row support satisfying a Hamming-distance sum bound gives a nonnegative Werner endpoint form on every complex coefficient matrix of rank at most two. The column support is arbitrary. Interchanging the two parties gives the corresponding result for restricted columns.

The six-word example has two indefinite blocks. The two negative test matrices have rank exactly three. Both blocks use part of the same diagonal coefficient in the rank-two proof. The seven-word example violates the sum bound. It only shows a limitation of this sufficient condition.

## Verification guide

All identifiers below are in the W93 namespace or its Examples namespace. The Lean sources quantify over finite index types. The two combinatorial hypotheses are explicit in the main theorem. The formal matrix result has no external theorem passed as a hypothesis.

| Manuscript | Lean statement and file |
| --- | --- |
| Product basis and entries, equations (3) and (4) | [localEntry, kernel](Base93.lean), [kernel_zero, kernel_diag, kernel_abs](Entry93.lean), [sameLabelSign](Witness94.lean) |
| Theorem 1, support and weight assumptions | [frame, within, distW, share, capacity](Words94.lean) |
| Rank estimate, equation (6) | [diagBound](Rank93.lean), [fiberBound](Fiber93.lean) |
| Singleton blocks and allocation | [frame_inactive, cross_factor, cross_exact, allocate](Cost94.lean) |
| Theorem 1, arbitrary columns | [weightedEndpoint](Weighted94.lean), [rowSupportEndpoint](Support94.lean) |
| Corollary 2 and the obstruction on the full word set | [separated_frame, separated_capacity, full_not_frame](Bridge94.lean), [transposeForm, columnSupportEndpoint](Support94.lean) |
| Direct separated case | [rankTwoEndpoint](Endpoint93.lean) |
| Six words, Table 1 and two principal triples | [six_frame, six_capacity, six_distinct_sites, six_charge_split, six_negative_principal_forms](ExampleWide94.lean) |
| Six-word conclusion and full test matrices | [six_endpoint](Paper94.lean), [six_rank_three](Witness94.lean) |
| Five and seven words | [five_capacity, five_not_separated, seven_frame, seven_not_capacity](Examples94.lean), [five_endpoint](Bridge94.lean) |

The formalization uses the real part of the coordinate expansion in the displayed product basis. The proof of the diagonal estimate uses an orthonormal basis of the column space. The physical interpretation of the coordinates, general distillability criterion and bibliography are outside the formal proof. The Lean example checks the support conditions directly, including all 81 columns at every center. It does not parse the explanatory table. For at least two sites with at least two symbols the full set of words fails the frameproof condition. The unrestricted Werner endpoint remains unresolved here. Priority and independent review are unconfirmed.

## Reproduction

Use a built Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. From that checkout, with Bash and Python 3 available, run

    lake env bash /absolute/path/to/werner-endpoint/verify.sh

The script checks file hashes, builds all 16 modules in a fresh directory, replays them in the Lean kernel and runs a fresh replay of Paper94 and its dependencies. The standalone extension Witness94 imports Paper94 and is covered by the 16-module replay. Rebuild the PDF with pdfLaTeX in three passes.

## Evidence

[Compilation order](order.txt) · [All-module replay](evidence/modules.log) · [Fresh replay](evidence/paper-fresh.log) · [Checksums](SHA256SUMS)

The logs record Linux x86-64 builds. The 16-module build and kernel replay completed without errors or warnings. The separate fresh replay of the 15-module Paper94 entry and its transitive imports passed with the same 15 source hashes. Only the standard axioms propext, Classical.choice and Quot.sound occur in the printed dependencies. The archive contains the source files and recorded output. The verification script regenerates compiled objects.
