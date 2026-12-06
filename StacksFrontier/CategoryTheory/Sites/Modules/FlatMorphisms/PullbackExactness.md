# Exactness properties of module pullback

Module `StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.PullbackExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f` of ringed topoi presented by a continuous functor of sites (`RingedToposSiteHom`, both topoi at universes `u, u, u`), `pullbackTopos_preservesFiniteColimits` shows that the abstract module pullback `f.pullbackTopos` preserves finite colimits, with no hypothesis, because it is a left adjoint.

`pullbackTopos_preservesFiniteLimits` shows that it preserves finite limits when `f.u` is a morphism of sites and the inverse-image structure map `(auxHomH f).fSharp : f⁻¹O_Y ⟶ O_X` is flat in the sense of `SheafOfModules.IsFlatMapULift`. The proof uses the factorization `f^* ≅ g^* ⋙ h^*` (`pullbackFactorIso`) into the inverse image without change of rings, left exact by the site condition, and extension of scalars along `f⁻¹O_Y ⟶ O_X`, left exact by flatness (`pullbackTopos_auxHomH_preservesFiniteLimits`, through the identification of the abstract extension of scalars with the sheafified tensor product).

The module docstring also lists exactness of the pullback as a single statement; that combined result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PullbackExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
