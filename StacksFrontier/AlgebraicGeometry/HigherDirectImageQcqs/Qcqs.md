# Quasi-coherence of higher direct images

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated morphism f : X ⟶ S and a quasi-coherent module F on X, the instance `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage` gives quasi-coherence of Rᵖ f_* F for every p ∈ ℤ, with the higher direct images `(Scheme.Modules.pushforward f).rightDerivedPlus p` taken on the bounded below derived category. The instance `isQuasicoherent_rightDerived` gives the same for the ℕ-indexed `Functor.rightDerived`, through the comparison of the two indexings. Degree zero uses quasi-coherence of the direct image, and negative degrees vanish.

In positive degrees, quasi-coherence is checked on the affine opens of S, using the comparison of higher direct images with restriction to an open of the base, so the target may be taken affine. One then inducts over the quasi-compact opens of X (Tag 08DR), proving the assertion in all degrees up to the given one for every open immersion onto the open. Over an affine open the composite with f is an affine morphism, whose higher direct images are quasi-coherent; degree zero of a union is the direct-image case. For the union of a quasi-compact open and an affine open, the relative Mayer–Vietoris sequence places the term in question in a short exact sequence 0 → coker a → Rⁿ → ker d → 0 with a, d maps between quasi-coherent modules (biproducts of quasi-coherent modules being quasi-coherent over an affine base), so it is quasi-coherent by closure under kernels, cokernels and extensions.

The version for proper morphisms that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XJ](https://stacks.math.columbia.edu/tag/01XJ) | `isQuasicoherent_higherDirectImage` | quasicoherence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.10 | `isQuasicoherent_higherDirectImage` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/Qcqs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_isProper`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
