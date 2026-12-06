# Restriction of module presheaves commutes with sheafification

Module `StacksFrontier.AlgebraicGeometry.SymAlgebraQcohPieces.Restrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : Y ⟶ X`, `opensComparison` and `ringComparison` compare the structure sheaf of `Y` on an open with that of `X` on its image, through `(f.appIso W).inv`. `presheafRestrict f` restricts presheaves of modules along `f` by pushforward along this ring comparison. The instances `isLocallySurjective_presheafRestrict_map` and `isLocallyInjective_presheafRestrict_map` show that the restriction preserves local surjectivity and local injectivity, because covering sieves can be compared along the functor of images of opens.

`restrictSheafificationIso` applies these facts to the sheafification unit and gives `(P|_f)^# ≅ (P^#)|_f`: sheafification after restriction is restriction (by `Scheme.Modules.restrictFunctor f`) after sheafification. For an affine open `V ⊆ X`, `isQuasicoherent_restrict_ι_of_fromSpec` transfers quasi-coherence of the restriction of a module `M` along `fromSpec : Spec Γ(X, V) ⟶ X` to quasi-coherence of its restriction along `V.ι`, using the isomorphism `V ≅ Spec Γ(X, V)` and compatibility of restriction with composition.

The module docstring also announces, as a main result, a lemma identifying Mathlib's sheaf-level restriction with `presheafRestrict`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymAlgebraQcohPieces/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ImmersionRestrict.presheafRestrict_obj_eq`, `Stacks.AlgebraicGeometry.ImmersionRestrict.restrictFunctor_obj_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
