# When the composition morphism of derived internal Homs is invertible

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCompositionModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The setting is a ringed site X (`RingedSite.{u, u, u}`, with sheaf of rings 𝒪), not only a ringed space. The criteria assume `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable, the total tensor complexes existing, a derived category in universe d, a derived tensor product datum T and a derived internal Hom datum Hd. The composition morphism of Tag 0A98 is c_{K,L,M} : RSheafHom(L, M) ⊗^L RSheafHom(K, L) ⟶ RSheafHom(K, M) (`derivedSheafHomComposition X T Hd`).

## Main definitions and results

- `compositionMapOfModels K J I f`: for complexes K, J, I and f : H ⟶ SheafHom^•(K, J), the morphism of complexes Tot(SheafHom^•(J, I) ⊗ H) ⟶ Tot(SheafHom^•(J, I) ⊗ SheafHom^•(K, J)) ⟶ SheafHom^•(K, I), the composition morphism of internal Hom complexes (Tag 0A91) precomposed with f in the right factor. It needs none of the hypotheses above.
- `isIso_derivedSheafHomComposition_iff_isIso_Q_map` and `isIso_derivedSheafHomComposition_iff_quasiIso_ofModels`: if J and I are K-injective, H is K-flat and Q(f) is invertible, then c at (Q(K), Q(J), Q(I)) is an isomorphism if and only if Q of `compositionMapOfModels` is, equivalently if and only if `compositionMapOfModels` is a quasi-isomorphism.
- `isIso_derivedSheafHomComposition_of_iso`: if c_{K,L,M} is invertible and K ≅ K', L ≅ L', M ≅ M', then c_{K',L',M'} is invertible.
- `isIso_derivedSheafHomComposition_of_quasiIso_ofModels`: for arbitrary K, L, M isomorphic to Q(E), Q(J), Q(I) with J, I K-injective, and a K-flat H with f : H ⟶ SheafHom^•(E, J) such that Q(f) is invertible, c_{K,L,M} is invertible when `compositionMapOfModels E J I f` is a quasi-isomorphism.
- `isIso_derivedSheafHomComposition_of_coversTop`: with the same data, and assuming `HasWeakSheafify` and `WEqualsLocallyBijective` on every slice site, if a family V covers the site (`X.J.CoversTop V`) and the restriction of `compositionMapOfModels E J I f` to each V i is a quasi-isomorphism, then c_{K,L,M} is invertible.

## Proof

The first criterion uses the imported model statement of Tag 0A98, in which c and the class of `compositionMapOfModels` differ by invertible factors (comparison isomorphisms for the models and a map induced by Q(f)). Transport along isomorphisms uses the naturality of c in the source and target and its dinaturality in the middle object, one variable at a time; the private lemmas say that tensoring with an invertible map of derived internal Homs is invertible. The local version combines this with the fact that quasi-isomorphy can be checked on a covering.

## Watch for

The hypothesis on f is invertibility of Q(f), not `QuasiIso f`; the two are equivalent by `DerivedCategory.isIso_Q_map_iff_quasiIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCompositionModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
