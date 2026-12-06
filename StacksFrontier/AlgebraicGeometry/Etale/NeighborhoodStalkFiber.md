# The unique point over an elementary étale neighborhood

Module `StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S, x ∈ X, and (U,u) an elementary étale neighborhood of f(x). Write b : Spec 𝒪_{U,u} → S for the stalk-spectrum map followed by U → S. `AlgebraicGeometry.EtaleNeighborhood.exists_preimage_fst_eq_singleton` and `preimage_fst_eq_singleton_of_apply_eq` give a singleton as the inverse image of x under X ×_S Spec 𝒪_{U,u} → X.

`AlgebraicGeometry.Scheme.Hom.eq_of_specializes` gives equality of two specialization-related points in a common fibre of a locally quasi-finite map, since the fibre is discrete. Thus `AlgebraicGeometry.Scheme.eq_of_fromSpecStalk_eq` leaves only the closed point of the stalk spectrum over f(x). Its residue field equals κ(f(x)) by the elementary hypothesis and the isomorphism on residue fields induced by a surjective stalk map (`Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks`). The pullback points over the resulting pair are parametrized by the spectrum of the tensor product of the residue fields over κ(f(x)); that tensor product is κ(x), so there is exactly one point.

The file declares the imported theorem `unramified_of_etale` a global instance, so étale morphisms are unramified by instance search in every file that imports it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/NeighborhoodStalkFiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
