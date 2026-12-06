# Elementary fibrations from local conditions along a fibre

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ClosedFibreSpreading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `T` be integral and normal, smooth over a field, and let `π : Xbar ⟶ T` be H-projective (admitting a closed immersion into projective space over T) and locally of finite presentation, with a section. Let `j : U ⟶ Xbar` be an open immersion with irreducible source and `i : Z ⟶ Xbar` a reduced closed subscheme with support the complementary closed set. Suppose that at every point over `s : T`, `π` is smooth and the topological dimension at that point of its fibre is one. Suppose also that `Z ⟶ T` is étale at all its points over `s`, and that both `Z` and `U` meet the fibre.

Then `exists_isElementaryFibration_of_closedFibre` gives an affine open neighbourhood S₀ of s and an elementary fibration to S₀, lying over `j ≫ π`, from the open subscheme (j ≫ π)⁻¹(S₀) of U. There is no closedness hypothesis on `s`. The proof removes the images of the complements of the smooth dimension-one locus and the étale locus, using properness; the resulting conditions hold over an affine open through `s`.

The lemma `irreducibleSpace_fiber_genericPoint_of_isOpenImmersion` gives irreducibility of the generic fibre for a smooth relative curve over an irreducible base with an irreducible open and a complementary closed subscheme locally quasi-finite over the base. The generic point of the open lies over the generic point of the base. The open is dense in that fibre because its complement is discrete, whereas every nonempty open in the smooth fibre has dimension one. In the spreading proof, smoothness then makes the generic fibre integral. The lemma `isIso_globalSections_of_isIntegral_of_section` identifies global functions of a proper integral scheme over a field with the field when there is a rational point: the functions form a finite field extension and evaluation at the point is a retraction.

In `isElementaryFibration_of_smoothOfRelativeDimension_of_etale_of_isIso`, the equality of generic-fibre functions with the residue field is an input, along with H-projectivity, relative smoothness of dimension one, and a nonempty reduced étale boundary. Stein factorization over the normal base and smoothness give geometrically irreducible fibres. The boundary is proper and locally quasi-finite, hence finite, and its nonempty open and closed image is the whole base. In the spreading result the given section supplies the rational point needed for the generic-fibre input.

The conclusion in the form of an elementary fibration neighbourhood, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/ClosedFibreSpreading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_elementaryFibrationNeighbourhood_of_closedFibre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
