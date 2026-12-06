# Quasi-coherence of higher direct images by open induction

Module `StacksFrontier.AlgebraicGeometry.QcohInduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `F` and a quasi-compact, quasi-separated morphism `f : X ⟶ S`, the instance `higherDirectImage_isQuasicoherent` proves quasi-coherence of `(R^p f_*) F` in the integer-indexed derived functors, for all `p`.

`QcohImage f F U`, for an open `U ⊆ X`, requires quasi-coherence of all higher direct images of `j^* F` along `j ≫ f` for every open immersion `j` with image `U`. Over an affine base, `qcohImage_of_isAffineOpen` gives it for affine `U`, by the vanishing-and-quasi-coherence theorem for higher direct images along an affine morphism. `qcohImage_sup` glues from two opens and their intersection using the Mayer–Vietoris sequence: degrees `m` and `m + 1` on the two pieces and on the intersection give quasi-coherence of the middle term `R^(m+1)` by the closure properties. `qcohImage_top` applies quasi-compact open induction, and `isQuasicoherent_rightDerivedPlus_of_isAffine` evaluates at the identity immersion. Restriction of higher direct images to affine opens of `S` gives the general result. The open-image formulation permits the intersections and unions to be viewed through different open immersions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XJ](https://stacks.math.columbia.edu/tag/01XJ) | `higherDirectImage_isQuasicoherent` | quasicoherence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.2.3 | `higherDirectImage_isQuasicoherent` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohInduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
