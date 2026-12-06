# Duality of perfect complexes from the composition and right unit laws

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedApplicationCompositionLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, and give D(𝒪_X) the monoidal structure `derivedMonoidalStructure` (derived tensor product ⊗, associator α, right unitor ρ). Write L^∨ = RSheafHom(L, 𝒪_X) (`derivedDual`), app for the application morphism `derivedSheafHomCounit` (Tag 08J8), cmp for the composition morphism `derivedSheafHomComposition` (Tag 0A8V) and Φ_{L,M} : M ⊗ L^∨ ⟶ RSheafHom(L, M) for the canonical map `derivedTensorDualToSheafHom` (Tag 08I1).

`derivedTensorDualToSheafHom_eq_whiskerRight_composition` writes Φ_{L,M} as ι_M ▷ L^∨ followed by cmp at intermediate object 𝒪_X, where ι_M : M ⟶ RSheafHom(𝒪_X, M) is the inverse of `derivedStructureSheafHomIso`; it is a restatement of `derivedTensorDualToSheafHom_eq_composition` of an imported file.

`derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit_of_laws` proves, for arbitrary L and M and a morphism ev : L^∨ ⊗ L ⟶ 𝒪_X,

  (Φ_{L,M} ▷ L) ≫ app_{L,M} = α ≫ (M ◁ ev) ≫ ρ_M,

assuming two hypotheses: (C) `hcomp`, the composition law against application at intermediate object 𝒪_X with ev as the inner application, and (UR) `hunit`, the right unit law (ι_M ▷ 𝒪_X) ≫ app_{𝒪_X,M} = ρ_M. The proof is formal: an imported lemma for an arbitrary monoidal category, under the private alias `paste_composition_unit`, uses `comp_whiskerRight`, naturality of the associator in its left variable and the interchange law.

`exactPairingDerivedDualOfCompositionUnitLaws` gives, for a perfect K, the exact pairing `ExactPairing K K^∨` with coevaluation `derivedDualCoevaluation` and evaluation `derivedDualEvaluation` (K^∨ a left dual of K in the sense of Tag 0FFP, part of Example 0FPC), from (C) and (UR) at L = M = K with ev the evaluation; it feeds the result above into `exactPairingDerivedDualOfApplicationLaw`.

Both main results take (C) and (UR) as hypotheses. The module docstring names the lemmas that establish them in other files, but this file does not apply them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationCompositionLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
