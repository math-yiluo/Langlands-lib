# Injective module sheaves are acyclic for sections over an object

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.AcyclicityAndBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a Grothendieck topology on a small category C, R a sheaf of rings for J (all in one universe u) and U an object of C. The file proves that the underlying abelian sheaf of an injective sheaf of R-modules is right acyclic for the sections functor Γ(U, −) on sheaves of abelian groups.

## Main definitions and results

- `siteSections_preservesFiniteLimits` and `siteSections_additive`: Γ(U, −) on sheaves of abelian groups is left exact and additive.
- `freeSectionsSheaf J U` is the sheafification of the free abelian presheaf on the Yoneda presheaf of U; it corepresents Γ(U, −).
- `ExtVanishing J U` is the property of an abelian sheaf F that Extⁿ⁺¹(`freeSectionsSheaf J U`, F) = 0 for every n ∈ ℕ. `exists_mono_extVanishing`: every abelian sheaf embeds in one with this property, namely an injective one.
- For a short exact sequence 0 → F₁ → F₂ → F₃ → 0 of abelian sheaves with F₁ in `ExtVanishing J U`, `epi_sections_map_of_extVanishing` says that Γ(U, F₂) → Γ(U, F₃) is surjective. If F₂ is in the class too, `extVanishing_shortExact` says that so is F₃ and that the sequence of sections over U is short exact.
- `rightAcyclic_toSheaf_obj_of_injective`: for an injective I in `SheafOfModules R`, the abelian sheaf `(SheafOfModules.toSheaf R).obj I` is right acyclic for Γ(U, −) in the sense of `stacksRightAcyclic` (Tag 0157): the unit of the total right derived functor of Γ(U, −) on K⁺ is an isomorphism at this sheaf placed in degree 0.

The last result applies the criterion `Functor.le_rightAcyclic` (Tag 05T8) to the class `ExtVanishing J U`, whose two hypotheses are the lemmas before it. The first holds because higher Ext into an injective object vanishes; the second comes from the covariant long exact sequence of Ext, once sections over U are identified with maps out of `freeSectionsSheaf J U` by `ModuleSheafCohomology.evaluationRepresentation`. That the underlying abelian sheaf of an injective module sheaf lies in the class is `ModuleSheafCohomology.ext_eq_zero_of_injective_toSheaf` of an imported file (Tag 03FD).

## Watch for

The derived categories are Mathlib's `HasDerivedCategory.standard` construction, made a local instance. The module docstring also announces the comparison of Tag 01F1 part (1) between module and abelian-sheaf cohomology for bounded below complexes; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/AcyclicityAndBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 8 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
