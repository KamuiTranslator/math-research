# Kamui Translator · Mathematics

Research papers and proofs from **KAMUI Decision AI**. Open a paper for the argument, or follow its proof guide to the exact Lean statements, assumptions and instructions for reproducing the checks.

[Try a proof in Proof Lab](https://kamuitranslator.com/apps/proof-lab) · [Research notes](#research-notes) · [Paper catalogue](papers/index.json)

## Papers

| No. | Paper | Proofs | Download |
| --- | --- | --- | --- |
| 001 | [Rigidity and local stability of the antisymmetric subspace](papers/antisymmetric-subspace/antisymmetric-subspace.pdf) | [Lean](papers/antisymmetric-subspace/Paper92.lean) | [ZIP](archives/antisymmetric-subspace-with-lean.zip) |
| 002 | [A Hamming distance criterion for rank-two positivity at the Werner endpoint](papers/werner-endpoint/werner-endpoint.pdf) | [Lean](papers/werner-endpoint/Paper94.lean) | [ZIP](archives/werner-endpoint-with-lean.zip) |
| 003 | [Discriminant exponents for the minimal integral Mahler measure of quartic Galois fields](papers/mahler-quartic-fields/mahler-quartic-fields.pdf) | [Lean](papers/mahler-quartic-fields/Paper91.lean) | [ZIP](archives/mahler-quartic-fields-with-lean.zip) |
| 004 | [Kaneko–Koike Conjecture 2 at depth two](papers/quasimodular-positivity/papers/depth-two.pdf) | [Lean](papers/quasimodular-positivity/src/DepthTwoExact.lean) | [ZIP](archives/quasimodular-positivity-with-lean.zip) |
| 005 | [Strict positivity for Lee’s modular forms and a sharp convolution bound](papers/quasimodular-positivity/papers/lee.pdf) | [Lean](papers/quasimodular-positivity/src/StrictG.lean) | [ZIP](archives/quasimodular-positivity-with-lean.zip) |
| 006 | [An unknot diagram requiring at least four extra crossings](papers/unknot-four-crossings/unknot-four-crossings.pdf) | [Lean](papers/unknot-four-crossings/lean/Full84.lean) | [ZIP](archives/unknot-four-crossings-with-lean.zip) |

Papers 004 and 005 share one ZIP archive.

### What each paper establishes

**001 · Quantum information.** An equality argument proves [Song and Chen’s Conjectures 12 and 13](https://arxiv.org/pdf/2508.11308v2#page=7). A separate estimate determines the dimension exponent for local stability. The [Lean statements](papers/antisymmetric-subspace/Paper92.lean) use [three explicit literature inputs](papers/antisymmetric-subspace/README.md#literature-inputs).

**002 · Quantum information.** A condition on the row or column support gives rank-two positivity for arbitrary tensor powers at the Werner endpoint. The [sufficient condition](papers/werner-endpoint/#verification-guide) leaves the unrestricted problem open.

**003 · Number theory.** Every real exponent strictly between $1/6$ and $1/4$ occurs in the construction for totally real cyclic quartic fields. The [expanded Lean supplement](papers/mahler-quartic-fields/#what-the-lean-supplement-establishes) derives the conclusions of Theorems 1 and 9 from explicit number-field inputs.

**004 · Modular forms.** At level one and exact depth two, the coefficients after the normalized leading term are strictly positive. This covers even weights at least four except weight six, where there is no form of exact depth two. Depths three and four and the denominator question remain outside the result.

**005 · Modular forms.** The series in [Lee’s Remark 4.26](https://arxiv.org/pdf/2608.15415v2#page=29) has strictly positive coefficients in every degree for positive $N$. The [proof guide](papers/quasimodular-positivity/) separates the formal power series results of Papers 004 and 005 from their analytic interpretation.

**006 · Knot theory.** An 84-crossing diagram of the unknot cannot be simplified by Reidemeister moves without passing through a diagram with at least 88 crossings. The lower bound is proved by a computation and, for spherical polygons, by a [Lean proof without hypotheses](papers/unknot-four-crossings/#what-lean-checks). Whether 88 crossings are enough remains open, as does the conjecture that the number of extra crossings is unbounded.

## Research notes

- [Four convex polyiamonds cannot have defect one](notes/four-polyiamonds/four-polyiamonds.pdf) · [PDF and source ZIP](archives/four-polyiamonds-source.zip) · Four pairwise noncongruent convex pieces of a regular lattice hexagon cannot have largest and smallest areas differing by one unit triangle. The geometric reduction and the Lean arithmetic checks are explained separately. [Public discussion](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem/discussions/1#discussioncomment-20379352)
- [The area of a right-angle spirolateral](notes/spirolateral/spirolateral.pdf) · [PDF and source ZIP](archives/spirolateral-source.zip) · Proofs of the explicit formula and generating function posed in revision 11 of [OEIS A402918](https://oeis.org/A402918), with Lean sources.

## Reading and citing the collection

Paper numbers stay fixed across revisions. The [catalogue](papers/index.json) records versions and checksums. For a reproducible citation, link to the paper at a specific Git commit. Each proof guide states which claims Lean checks and which hypotheses enter from the literature. We welcome corrections and independent verification through [Issues](https://github.com/KamuiTranslator/math-research/issues). Inclusion here carries no claim of priority or journal acceptance.

[How papers are added and revised](PUBLICATION.md)
