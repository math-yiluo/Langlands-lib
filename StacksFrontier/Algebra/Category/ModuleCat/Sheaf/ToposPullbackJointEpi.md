# Inverse image of the joint epimorphism from finite-rank factorizations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackJointEpi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix the length `n` of a relation for a sheaf of modules `M` over a sheaf of rings `R` with commuting sections. For each `l : ℕ` take the map from the sheaf of rank-`l` factorizations to the sheaf of length-`n` relations. Assume the map induced from the coproduct of all the sources is epi, the condition used in Stacks 08FC(2).

`epi_sigmaDesc_factorizationToRelation_map` proves the analogous coproduct map is epi for the inverse-image ring and module. The functor Φ must preserve finite limits, the indicated coproduct, and epimorphisms; the source, mapped-family and target coproducts are assumed to exist. The relevant forgetful functors on both sites are assumed to send sheaves to sheaves.

The proof identifies the transported relation sheaf using preservation of finite limits. By checking each coproduct injection, `sigmaComparison_comp_map_sigmaDesc` and `sigmaDesc_comp_eq` factor the transported epimorphism through the target coproduct map, which is therefore epi. Beyond its compatibility with the factorization-to-relation maps, no property of the rank-by-rank factorization comparison is used. This is an epimorphism statement contributing to Stacks 05VD, not a sheafification or local-surjectivity argument.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackJointEpi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
