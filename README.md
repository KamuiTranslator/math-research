# Kamui Translator · Mathematics

Private collection of manuscripts and reproducible Lean proofs.

## Rigidity and local stability of the antisymmetric subspace

[Read the paper](papers/antisymmetric-subspace/antisymmetric-subspace.pdf) · [Proof guide and literature inputs](papers/antisymmetric-subspace/README.md) · [Download the complete package](archives/antisymmetric-subspace-with-lean.zip)

The paper treats Song and Chen’s Conjectures 12 and 13 on entanglement witnesses and antisymmetric subspaces. It also determines the order of the optimal local stability constant in unnormalized Hilbert–Schmidt distance.

| Result | Formal statement |
| --- | --- |
| Theorem 1 · Conjecture 13 | [SC92.conjecture13](papers/antisymmetric-subspace/Equality92.lean#L10) |
| Theorem 2 · Conjecture 12 | [SC92.conjecture12](papers/antisymmetric-subspace/Equality92.lean#L17) |
| Theorem 3 · Local stability | [SC92.stability](papers/antisymmetric-subspace/Paper92.lean#L44) |

All 33 modules passed Lean 4.35.0 checks. The formal proofs take three cited results as explicit inputs. See the [final declarations and axiom reports](papers/antisymmetric-subspace/evidence/Paper92.log) and the [verification guide](papers/antisymmetric-subspace/README.md#reproduction).

Manuscript and Lean sources S92-R1 · Archive S92-R1.1 · 15 December 2026
