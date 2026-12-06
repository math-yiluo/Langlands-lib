# Passing ideal annihilation to the generic stalk

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealFiltration.GenericStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`stalkKilledByMaximalIdeal_of_definingIdeal_kills_sections`: let `i : Z ⟶ X` be a closed immersion with Z integral and generic point η, and F an `𝒪_X`-module. If, on every open U containing `i η`, every section of the defining ideal of i multiplied by any section of F over U is zero, then the maximal ideal of `𝒪_{X, i η}` kills the stalk of F at `i η`.

Proof, through three private lemmas:

- `ker_stalkMap_eq_maximalIdeal`: the stalk map of i at η is surjective onto the local ring of Z at η, which is a field, so its kernel is the maximal ideal of `𝒪_{X, i η}`.
- `exists_definingIdeal_section_germ_of_stalkMap_eq_zero`: a germ killed by the stalk map is represented by a section whose image vanishes near η; since i is a closed embedding, that neighbourhood comes from an open of X, and shrinking the representative puts it in the defining ideal.
- `schemeModule_germ_smul`: the germ of a product `r • s` is the product of the germs.

Representing the module germ on the same open then reduces the stalk statement to the hypothesis on sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/GenericStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentDevissage.exists_definingIdealOfHom_section_germ_eq_of_stalkMap_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
