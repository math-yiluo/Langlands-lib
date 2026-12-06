# Presheaves of relations and their finite-free factorizations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRelationSheaves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf F of modules over a sheaf O of commutative rings on a site (C, J), with the sections of O and F in a universe w independent of those of the site, `Stacks.SheafOfModules.RelationData` over an object U records a coefficient tuple a, a tuple of sections s of the same length n, and Σᵢ aᵢsᵢ = 0. The structure `FactorizationData` of rank l records a, sections tₖ for k < l and a matrix B with Σᵢ Bₖᵢaᵢ = 0 for every k. The factored sections are not part of the data; they are recovered as sᵢ = Σₖ Bₖᵢtₖ.

Restriction of all entries, `relationRestrict` and `factorizationRestrict`, preserves the defining equations (`sum_smul_map_eq_zero`, `sum_mul_map_eq_zero`) and is functorial; the identity case uses `ringSheaf_map_id_apply` and `val_map_id_apply`. This gives the presheaves of sets `relationPresheaf` and `factorizationPresheaf`, valued in `Type w`; the latter takes the disjoint union over all finite ranks. The map `relationOfFactorization`, with components `relationOfFactorizationApp`, keeps the coefficients and sends a factorization to the sections Σₖ Bₖᵢtₖ. The relation equation follows from the matrix condition by commutativity of the section rings and interchange of finite sums (`Stacks.SheafOfModules.ringSheaf_mul_comm` and `Stacks.SheafOfModules.sum_sum_mul_smul` of another file); naturality is linearity of restriction.

The theorem `hasLocalSingleRelationFactorizations_iff_isLocallySurjective` states that F has local finite-free factorizations of every single relation (`HasLocalSingleRelationFactorizations` of `FlatRelations`, part (2) of Stacks 08FC) if and only if `relationOfFactorization O F n` is locally surjective for every n. The image sieve of a relation over U consists of the arrows V ⟶ U on which the restricted relation factors, and a sieve containing a covering sieve covers. Different arrows may use factorizations of different ranks. The construction assumes that forgetting commutativity preserves the sheaf condition for O. The module docstring also announces a flatness corollary; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatRelationSheaves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 33 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isFlat_iff_isLocallySurjective_relationOfFactorization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
