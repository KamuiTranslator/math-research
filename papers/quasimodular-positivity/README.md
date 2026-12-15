# Two positivity theorems for quasimodular forms

**Kamui Translator · KAMUI Decision AI**

[004 · Kaneko–Koike Conjecture 2 at depth two](papers/depth-two.pdf) · [005 · Strict positivity for Lee’s modular forms and a sharp convolution bound](papers/lee.pdf) · [Download both with Lean](../../archives/quasimodular-positivity-with-lean.zip)

These two articles share a Lean development. The source identifiers 003 and 002 in the historical replay correspond to Papers 004 and 005 respectively. The present edition restores the full title and author information for the two references by Peter J. Grabner. The mathematical results and Lean source files are unchanged.

## Results

- **Paper 005.** For every positive integer \(N\), all coefficients of Lee's formal series \(\widetilde G_{4N}\) are strictly positive. The main declaration is `UncertaintyPrinciple.coeff_gtildeSeries_strict`. The three Ramanujan differential identities needed for this assertion are proved in `Three.lean`. [Lee, Remark 4.26](https://arxiv.org/html/2608.15415v2#S4.Thmtheorem26)
- **Paper 004.** For every even \(w\ge4\), \(w\ne6\), a unique normalized extremal series of exact depth two exists in the homogeneous level-one Eisenstein-polynomial span. All its coefficients at \(n\ge\lfloor w/4\rfloor\) are strictly positive. The Lean theorem `KK.depth_two_complete` gives existence, exact depth, normalization, uniqueness, and positivity. Its statement and those of the preceding real and complex-coefficient results are in `src/DepthTwoExact.lean`. [Kaneko and Koike, Definition 1.2 and Conjecture 2](https://doi.org/10.2206/kyushujm.60.457)
- The Lean declarations concern formal power series. Their application to analytic quasimodular or modular forms uses the published analytic identification of Lee's family in Paper 005 and the classical level-one generation theorem in Paper 004. The quantitative kernel estimate and sharpness in Paper 005 have separate mathematical arguments. The three compilations here audit the stated formal-series assertions. The distribution carries no claim of priority or independent peer review.

## Offline replay

Use Bash, Python 3, the installed **Lean 4.35.0** compiler, and a previously populated mathlib cache for revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Supply a local copy of [seewoo5/posqmf at commit 4431f9facdfabcf0d390c3cc23ffe3c5d85ffcf7](https://github.com/seewoo5/posqmf/tree/4431f9facdfabcf0d390c3cc23ffe3c5d85ffcf7). The script accepts the repository root or its Lean project directory. It uses the local compiled mathlib dependencies from the prepared checkout or the separately supplied cache.

    ./replay.sh /path/to/posqmf /path/to/new-results

The output directory must be new. Omitting the second argument creates a fresh directory under the current directory. A standalone compiler and mathlib installation can be selected as follows.

    LEAN_BIN=/path/to/lean-4.35.0/bin/lean \
    MATHLIB_DIR=/path/to/prebuilt/mathlib \
      ./replay.sh /path/to/posqmf /path/to/new-results

The checkout's `posqmf/lean/.lake/packages`, or the separate mathlib project's `.lake/packages`, must supply the compiled transitive mathlib dependencies. The replay reads the prebuilt mathlib libraries and hashes the designated upstream sources. It compiles the three small project prerequisites (`QuasiModularForms.Basic`, `QuasiModularForms.Eisenstein`, `SigmaBounds`) into the new directory. The proof order is `Three.lean`, locally generated `Integrated.lean`, then `DepthTwoExact.lean`. In the middle step `assemble.py` reads the pinned modules, replaces the three Ramanujan axiom declarations with proved identities from `Three`, and appends the proof for Paper 005. The checkout is read-only throughout. The generated integration is available in the local output for inspection.

## Evidence

The recorded run produced three Ramanujan audit lines, three audit lines for the integrated module, and 27 audit lines for the depth-two module. Every reported axiom belongs to the allowlist `propext`, `Classical.choice`, `Quot.sound`. The evidence directory contains the compiler version, named declarations with axiom lists, assembly inputs and a replay summary. The cache is an input to the replay; the dependency toolchain and all of mathlib are outside this bundle.

`SHA256SUMS` records the distributed files. To check it without compiling, run

    python3 verify.py hash SHA256SUMS .

`upstream.sha256` gives the expected bytes of the project files consumed by the replay. A source archive can be used if these fingerprints match. For an actual Git checkout the script also checks its commit. `evidence/source-provenance.json` contains the hashes of the originally checked KAMUI sources and those of the distributed copies. Only standalone editorial comments differ in the latter. Both papers and their corresponding TeX sources are included in `papers/`.

KAMUI Decision AI · [Kamui Translator](https://kamuitranslator.com/)
