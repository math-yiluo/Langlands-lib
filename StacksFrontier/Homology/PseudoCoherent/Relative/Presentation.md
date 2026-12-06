# Independence of polynomial presentations in pseudo-coherence

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Presentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type algebra A over a commutative ring R and K in the derived category of A-modules in universe `max u v` (u the universe of R), `isPseudoCoherentFrom_polynomialPresentation_independent` states that the restriction of K along some surjective R-algebra map R[x₁, …, xₙ] → A is m-pseudo-coherent exactly when its restriction along every such map is; it states the same for pseudo-coherence in every degree.

The proof compares two presentations by adjoining variables and evaluating them at lifts of their images, using invariance under changes of variables and under evaluation of a variable at zero, and moves the property along the resulting surjections. `restrictScalarsDerivedCompIso` and `isPseudoCoherentFrom_restrictScalars_comp_iff` identify restriction along a composite with successive restrictions, and `isPseudoCoherentFrom_iff_restrictScalars` shows that restriction along f : R → S preserves and reflects m-pseudo-coherence when S is a pseudo-coherent R-module.

With R, A and M in one universe, `nonempty_finiteFreeModuleResolution_iff_of_surjective` shows that an A-module M has a resolution by finite free modules over one surjective polynomial presentation of A exactly when it has one over another; no finite-type hypothesis is stated. `PrincipalResolution.quotientModule` is S/(f) as an S-module, and `PrincipalResolution.isModulePseudoCoherent` proves it pseudo-coherent when multiplication by f is injective, by the two-term finite free resolution S → S → S/(f).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [065H](https://stacks.math.columbia.edu/tag/065H) | `isPseudoCoherentFrom_polynomialPresentation_independent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Presentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
