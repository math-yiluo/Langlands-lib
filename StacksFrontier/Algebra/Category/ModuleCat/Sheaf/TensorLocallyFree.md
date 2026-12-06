# Extending maps of module presheaves along locally bijective maps

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorLocallyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring presheaf `R` on `(C,J)` and a locally bijective module-presheaf map `f : P ⟶ Q`, a map `P ⟶ N` into a module presheaf whose underlying abelian-group presheaf is a sheaf extends uniquely to `Q`. This is `Stacks.SheafOfModules.TensorLocalProperties.existsUnique_moduleHom_of_locallyBijective`, bundled by `moduleHomEquiv_of_locallyBijective`. The proof extends the underlying set map and verifies linearity on a cover using local lifts and separatedness. Consequently, `iso_of_locallyBijective` gives an isomorphism `M ≅ N` of module sheaves over a ring sheaf receiving locally bijective maps `P ⟶ M.val`, `Q ⟶ N.val` from isomorphic module presheaves `P ≅ Q`; uniqueness forces the two extensions to be inverses.

The file names `presheafRestriction` to a slice and `sheafificationUnit` over a fixed ring sheaf, the latter assuming weak sheafification of abelian groups with the local-bijectivity characterization. The rings and module sections share one universe. The cocone `typeProdCocone` with apex `K × I` is a coproduct of `K` copies of `I` in types, by `typeProdCocone_isColimit`. The module docstring also describes local freeness results not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorLocallyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 7 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
