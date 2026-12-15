# Kamui Translator · Mathematics

This private archive groups research by manuscript. Each paper has a permanent number, a folder, and a downloadable package. Revisions keep the same number. Results within a paper share one record.

## Papers

| No. | Manuscript | Field | PDF | Lean | Package |
| --- | --- | --- | --- | --- | --- |
| 001 | [Rigidity and local stability of the antisymmetric subspace](papers/antisymmetric-subspace/) | Quantum information | [8 pages](papers/antisymmetric-subspace/antisymmetric-subspace.pdf) | [33 modules](papers/antisymmetric-subspace/order.txt) | [ZIP](archives/antisymmetric-subspace-with-lean.zip) |
| 002 | [A Hamming distance criterion for rank-two positivity at the Werner endpoint](papers/werner-endpoint/) | Quantum information | [5 pages](papers/werner-endpoint/werner-endpoint.pdf) | [16 modules](papers/werner-endpoint/order.txt) | [ZIP](archives/werner-endpoint-with-lean.zip) |

### Paper 001

Song and Chen’s Conjectures 12 and 13 follow from a common equality argument. The paper also determines how the local stability constant grows with the dimension.

| Result within the paper | Formal statement |
| --- | --- |
| Theorem 1 · Conjecture 13 | [SC92.conjecture13](papers/antisymmetric-subspace/Equality92.lean#L10) |
| Theorem 2 · Conjecture 12 | [SC92.conjecture12](papers/antisymmetric-subspace/Equality92.lean#L17) |
| Theorem 3 · Local stability | [SC92.stability](papers/antisymmetric-subspace/Paper92.lean#L44) |

The formal proofs use three [explicit literature inputs](papers/antisymmetric-subspace/README.md#literature-inputs). All 33 modules passed Lean 4.35.0 checks. External peer review and priority remain unconfirmed.

[Verification log](papers/antisymmetric-subspace/evidence/Paper92.log) · [Reproduction guide](papers/antisymmetric-subspace/README.md#reproduction) · [Manuscript source](papers/antisymmetric-subspace/antisymmetric-subspace.tex) · [Checksums](papers/antisymmetric-subspace/SHA256SUMS)

Manuscript S92-R1 · Archive S92-R1.1 · 15 December 2026

### Paper 002

The paper proves a sufficient condition for rank-two positivity at the Werner endpoint for arbitrary tensor powers. The six-word example exhibits two indefinite blocks sharing a diagonal entry. The unrestricted endpoint remains open in this work.

[Proof guide](papers/werner-endpoint/README.md) · [Main statement](papers/werner-endpoint/Weighted94.lean) · [Verification log](papers/werner-endpoint/evidence/Paper94.log) · [Rank-three witnesses](papers/werner-endpoint/Witness94.lean) · [Manuscript source](papers/werner-endpoint/werner-endpoint.tex)

Manuscript W2-R1 · Archive W2-R1.1 · 15 December 2026

## Archive conventions

Keep each paper’s manuscript, proof sources, dependencies, and verification evidence together under `papers/<slug>/`. The matching `archives/<slug>-with-lean.zip` contains that folder. Record the manuscript version, archive version, verification scope, and release status in the [paper catalogue](papers/index.json). Research notes and prospective projects stay outside the paper count.
