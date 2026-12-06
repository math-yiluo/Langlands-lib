# Reading a finite-free factorization as a relation

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FactorizationToRelation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings and `M` a sheaf of `R`-modules on a site, with sheaf composition along the forgetful functors from rings and abelian groups to sets. `Stacks.Sheaves.RelationSheaf.factorizationToRelationAmbient` preserves the coefficient tuple aᵢ and sends the generator tuple tₖ and matrix Bₖᵢ to the module tuple xᵢ = ∑ₖ Bₖᵢ • tₖ.

On the factorization sheaf, ∑ᵢ Bₖᵢ aᵢ = 0 for each k. With commutativity of the section rings explicitly assumed, `factorizationIota_comp_toRelationAmbient_comp_relationContract` reassociates ∑ᵢ aᵢ • xᵢ into the sum of row contractions acting on the tₖ, which vanishes. Thus the ambient map, restricted to the factorization sheaf, lifts to the relation sheaf (an equalizer), giving `Stacks.Sheaves.RelationSheaf.factorizationToRelation`.

For a functor `Φ` between the categories of set-valued sheaves that preserves finite products, `Stacks.Sheaves.ToposPullback.inv_comp_map_toRelationAmbient` and `hom_comp_toRelationAmbient` show that the ambient map is transported by the two product comparisons, checking coefficients and elements under the projections. If `Φ` preserves finite limits as well, `Stacks.Sheaves.ToposPullback.factorizationSheafComparison_comp_factorizationToRelation` gives the corresponding square for the equalizers, using those ambient identities after composition with the inclusion of the relation sheaf. The sites on both sides have the stated sheaf-composition hypotheses; the commutativity assumption on the original sections is transported to the pulled-back ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FactorizationToRelation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
