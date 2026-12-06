# A Tate resolution of a polynomial presentation

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.TateColimitResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R`, `S` be commutative rings, `S` an `R`-algebra, and `φ : MvPolynomial σ R →ₐ[R] S`.

## Main definitions and results

- `resolutionBase φ` is the base of Tate's tower: the polynomial ring in degree zero with zero differential and the kernel of `φ` as the family of cycles to kill. The polynomial ring is first moved by `ULift` into universe `max u v w` (`resolutionCoefficientRing`, `resolutionCoefficientEquiv`, `resolutionPresentation`).
- `resolutionAlgebra` and `resolutionDifferential` are the colimit of the tower and its differential; `resolutionCoefficient` embeds `R[xᵢ]` injectively, `resolutionVariable` gives the adjoined variables, and `mem_resolutionAlgebra_grade_zero_iff` says that degree zero is exactly the image of `R[xᵢ]`. `resolutionPolynomial` is the structure of a `GradedDividedPowerPolynomial` over `R[xᵢ]`, obtained from the mapping property of the colimit.
- `resolutionAugmentation` is the morphism to `S` in degree zero that restricts to `φ` (`resolutionAugmentation_coefficient`) and kills the variables; it vanishes in positive degrees (`resolutionAugmentation_positive`).
- `resolutionAugmentation_differential`: the augmentation kills every boundary.
- `tateResolution φ hφ`: for surjective `φ`, these data form a `Resolution R S σ φ`: each homogeneous piece is free over `R` (`GradedDividedPowerPolynomial.free_grade`), the augmentation is surjective, an element of degree zero killed by the augmentation is the differential of an element of degree one, and every cycle of positive degree is a boundary.

For `resolutionAugmentation_differential`, the elements all of whose homogeneous components have their differential killed by the augmentation form a subring (`resolutionBoundaryKernel`), by the Leibniz rule and the vanishing of the augmentation in positive degrees. It contains the coefficients, the variables and their divided powers, since the differential of a variable of degree one is the element of `ker φ` indexing it; hence it contains every finite stage and so everything. Exactness comes from `exists_tateColimitDifferential_boundary_of_base` and `exists_tateColimitDifferential_boundary_of_cycle`.

This is the existence half of Tag 09PN; the variables kill all cycles of each degree, so no finiteness is obtained.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PN](https://stacks.math.columbia.edu/tag/09PN) | `tateResolution` | resolution of any polynomial presentation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/TateColimitResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 34 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.resolutionAugmentation_variable`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
