# Composite right derived functors and sections of a pushforward

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.DerivedSectionsOfAPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B and G : B ⥤ C be additive functors between abelian categories, with enough injectives in A and B. If F sends every injective object of A to an object right acyclic for G (`stacksRightAcyclic`: the unit of RG at the object in degree 0 is invertible), `isIso_compComparison` proves that the canonical map R(G ∘ F) ⟶ RG ∘ RF on bounded below derived categories, `Functor.rightDerivedFunctorPlusComp` of an imported file of this library (Tag 05T2), is an isomorphism (Tag 015M). This is weaker than asking F to preserve injective objects. `compIso` is the resulting isomorphism. The proof is one direction of `Functor.isIso_iff_rightAcyclic_obj_injective`.

For a morphism f : X ⟶ Y of ringed spaces in `RingedSpace.{u, u}` and an open V of Y, `sectionsRestrictionIso` identifies the sections over f⁻¹V of an 𝒪_X-module, with scalars restricted along Γ(V, 𝒪_Y) ⟶ Γ(f⁻¹V, 𝒪_X), with the sections over V of its pushforward f_*; its components are identities, with simp lemmas `sectionsRestrictionIso_hom_app` and `sectionsRestrictionIso_inv_app`. `rightAcyclic_modulePushforward_obj` states that the pushforward of an injective 𝒪_X-module is right acyclic for Γ(V, −), part (2) of Tag 01EX, taken from an imported file.

The module docstring announces the isomorphism of derived functors expressing that derived sections commute with derived pushforward, and its characterization; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/DerivedSectionsOfAPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 6 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
