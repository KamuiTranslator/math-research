# Discriminant exponents for the minimal integral Mahler measure of quartic Galois fields

**Kamui Translator** · Paper 003 · [PDF](mahler-quartic-fields.pdf) · [LaTeX](mahler-quartic-fields.tex) · [Lean statements](Paper91.lean) · [Download with proofs](../../archives/mahler-quartic-fields-with-lean.zip)

[Paudel, Petersen and Wang](https://arxiv.org/pdf/2510.00295v1#page=2) asked which exponents strictly between $1/6$ and $1/4$ occur for totally real cyclic quartic fields. The paper constructs infinite families for every real exponent in this interval. It also gives quantitative counts of nonisomorphic fields and studies the generators attaining the minimum.

For each fixed $1/6 < \theta < 1/4$, the construction gives $\gg_{\theta} Z^{1/12+\theta/2}$ pairwise nonisomorphic fields $K$ with absolute discriminant $D_K \le Z$ and $M(\mathcal O_K) \asymp D_K^\theta$. The minimum runs over integral generators of $K$ over $\mathbb Q$.

## What the Lean supplement establishes

The [original preprint](https://github.com/KamuiTranslator/mahler-quartic-fields/tree/d5a3e4edda08502f1bc32fda67e4bfe88114ac32) describes the first eleven modules on page 13. This bundle keeps that PDF and contains a later, expanded formalization with 83 modules in total. The later results are conditional on explicit number-field data.

| Statement | Formalization | Inputs and scope |
| --- | --- | --- |
| Theorem 1 | [K91.theorem1_fields](TheoremOne91.lean) | Bounds for all six rows, assuming the family data in [K91.Published](Fields91.lean). |
| Theorem 9 | [Nine91.theorem9_fields](TheoremNine91.lean) | Minimality, equality up to sign and conjugacy, and the error bound under the stated [field data](Nine91Field.lean) and [radical hypotheses](Nine91Theorem.lean). |
| Key estimates | [Proposition 3](PropThree91.lean) and [Lemma 5](Paper91.lean) | Bounds for integral generators in the stated coordinates. |

The input data include parametrizations, discriminant formulas, integral bases and embedding information. See [Paudel, Petersen and Wang, §2](https://arxiv.org/pdf/2510.00295v1#page=5) and [Hudson and Williams](https://doi.org/10.1216/rmjm/1181073167). Instantiating all these data from first principles and identifying the supplied discriminant function with Mathlib’s absolute field discriminant remain outside this formalization.

## Verification

[Compiler output and axiom lists](evidence/Paper91.log) · [Additional declarations](evidence/Both91.log) · [Recorded checks](evidence/checks.json) · [Module order](order.txt) · [Checksums](SHA256SUMS)

The recorded checks used Lean 4.35.0 and [Mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). To replay, start in a built checkout of that Mathlib revision with its compiled dependencies, including Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient.

```sh
lake env bash /absolute/path/to/papers/mahler-quartic-fields/verify.sh
```

The script checks the archive, recompiles the modules and runs the Lean kernel checker on the paper entry. The compiler’s standard axioms and the mathematical hypotheses of a theorem are separate parts of the verification record.
