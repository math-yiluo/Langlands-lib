# Finite type under the relative spectrum equivalence

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecQcohEquivalence.FiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let π : Y = Spec_X A ⟶ X be the relative spectrum of a quasi-coherent algebra A, and G a quasi-coherent module on Y; `qcohObj` packages G as an object of the quasi-coherent subcategory, and its image under `relativeSpecQcohEquivalence` is the corresponding A-module. `algebraSectionsPreimage` makes 𝒪_Y(π⁻¹U) an A(U)-algebra through the inverse of `pushforwardRingIso`. `module_finite_sections_preimage` transfers finiteness of the sections over U of the corresponding A-module over A(U) to finiteness of G(π⁻¹U) over 𝒪_Y(π⁻¹U). These are the same sections with compatible actions, so a finite generating set over the former ring generates over the latter.

`isFiniteType_of_isFiniteType_pushforward` checks this on affine opens and their affine preimages, proving finite type of G from finite type of its corresponding A-module. `isFiniteType_inverse_obj` gives preservation of finite type by the inverse equivalence, using its counit. Finite type on the base side is as an A-module, not necessarily as an 𝒪_X-module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecQcohEquivalence/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.sections_preimage_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
