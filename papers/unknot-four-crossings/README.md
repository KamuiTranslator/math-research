# An unknot diagram requiring at least four extra crossings

Kamui Translator · Paper 006 · Manuscript KT84-R4 · Archive KT84-R4 · Edition 2026-12-16.5

[Read the paper](unknot-four-crossings.pdf) · [LaTeX source](unknot-four-crossings.tex) · [Final theorem](lean/Full84.lean) · [Computation](computation/)

## Result

The paper gives an 84-crossing diagram D of the unknot on the sphere. Every sequence of Reidemeister moves from D to a diagram with at most 83 crossings passes through a diagram with at least 88 crossings. Hence D needs at least four extra crossings before it can be simplified. The largest lower bound we found in the literature is three, by [Burton et al.](https://doi.org/10.1080/10586458.2022.2161676)

The paper does not determine whether 88 crossings are enough. It does not settle the conjecture that the number of extra crossings is unbounded.

## Two proofs of the lower bound

1. A C++ program computes the diagrams that can be reached from D with at most 87 crossings (Sections 4 to 6). See [computation](computation/).
2. A Lean proof treats diagrams given by spherical polygons with integer coordinates (Section 7). It does not use the output of the C++ program as an assumption.

## What Lean checks

`KT84.Final.full` has no hypotheses. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. It states that

* some generic polygon that reads the word d of D is unknotted, and
* every path of steps from a generic polygon that reads d to a polygon with at most 83 crossings contains a polygon with at least 88 crossings.

| Statement in the paper | Declaration |
| --- | --- |
| Polygons, words, steps, unknotted | [Generic](lean/KT84Actual_K72.lean#L51), [Reads](lean/KT84Actual_K72.lean#L91), [Step](lean/KT84Actual_K72.lean#L171), [Unknot](lean/KT84Actual_K72.lean#L202) |
| Theorem 7 | [FullClaim](lean/KT84Plane_K75b.lean#L257), proved by [KT84.Final.full](lean/Full84.lean#L8) |
| Every polygon reads a word, unique up to equivalence | [reading_exists](lean/KT84Read_K98.lean#L296), [reading_unique](lean/KT84Words_K80b.lean#L411), [reading_size](lean/KT84Words_K80b.lean#L547) |
| Steps of type 0 | [free_same](lean/KT84Free_K104.lean#L780) |
| Steps of types I, II and III | [one_loop](lean/KT84Moves_K82.lean#L597), [two_down](lean/KT84Moves_K82.lean#L974), [three_turn](lean/KT84Three_K107b.lean#L961) |
| Face count along a path | [step_planar](lean/KT84Plane_K75b.lean#L163) |
| Common face for type II | [edge_step](lean/KT84Edge_K110b.lean#L485), [turn_step](lean/TurnStep.lean#L728), [two_face](lean/LensFace.lean#L563) |
| Lower bound for words | [WordBarrier](lean/KT84Actual_K72.lean#L238), proved by [KT84.Floor87.floor](lean/Floor87.lean#L11) |
| The lists for the lower bound | [Tab86K](lean/Tab86K.lean), [Top87J](lean/Top87J.lean), [Edge87J](lean/Edge87J.lean), [Curl87J](lean/Curl87J.lean) |
| The polygon with 330 vertices | [regular, spells](lean/Reads84.lean#L85), [chain](lean/Initial84.lean#L52), [flat](lean/Initial84.lean#L61) |

Some intermediate files state results under explicit assumptions. The final theorem has none.

## What is proved only in the paper

* Theorem 1 for arbitrary diagrams. It follows from the lower bound for words and from three facts proved in the text: D has the word d, the word of a diagram on the sphere satisfies the face count, and every Reidemeister move is one of the listed operations (Proposition 5).
* Lemma 3, which shows that D is a diagram of the unknot by a connected sum.
* The correctness of the C++ program, for the first proof.

The existence of a path from D to a diagram with at most 83 crossings is not part of `KT84.Final.full`.

## Reproduction

The proof needs Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and no other library. With `lean` on the path and Python 3, run

```sh
python3 verify.py --jobs 4
```

The script compares all files with [SHA256SUMS](SHA256SUMS), compiles the 934 files in the order of their imports and prints the final theorem with its axioms. Use `--files-only` to check only the digests. The recorded compilation times add up to about 41 hours on one core, and one file used 5.2 GiB of memory. Rebuild the PDF with pdfLaTeX in three passes.

## Record

Manuscript R4 corrects two passages in the proofs of formula (2) and Proposition 5 and states the status of the Lean check in the paper. The theorems, the computation and the Lean files are the same as in R3.

[Output of the final file](evidence/Full84.log) · [Lean version](evidence/lean.version) · [All files with digests, exit codes, times and memory](evidence/modules.tsv) · [Order of compilation](order.txt) · [Checksums](SHA256SUMS)

The files were compiled one by one on Linux x86-64 during development, and all 934 ended with exit code 0. Times are missing for 42 files. The complete proof has not yet been recompiled in a single run with `verify.py`, and it has not been replayed in full by `leanchecker` or by another proof checker. The lists in 785 of the files were generated by scripts. The other files were written individually by AI systems. Neither the proof nor the definitions have been reviewed outside the project. Comments in the Lean files contain working labels from the development.
