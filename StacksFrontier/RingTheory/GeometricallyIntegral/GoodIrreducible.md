# Projectivity from the two fibre-locus constructibility inputs

Module `StacksFrontier.RingTheory.GeometricallyIntegral.GoodIrreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible_halves`: let `R → S` be flat and of finite presentation, with `S ⊗[R] κ(p)` geometrically integral over `κ(p)` for every prime `p` of `R`. Assume, as two hypotheses, that for every Noetherian ring `A` and finite-type `A`-algebra `C` the geometrically reduced fibre locus and the geometrically irreducible fibre locus of `C` over `A` are constructible. Then `S` is a projective `R`-module.

The two constructibility statements give constructibility of the geometrically integral fibre locus (`Algebra.isConstructible_geometricallyIntegralFibreLocus`), which is the single hypothesis of `Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible`.

The module docstring also announces the spreading of a reducible generic fibre and the related results on the geometrically irreducible fibre locus; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/GoodIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Algebra.bot_mem_comap_image_basicOpen_of_free`, `Algebra.exists_basicOpen_subset_geometricallyIrreducibleFibreLocus_iff_isConstructible`, `Algebra.exists_ne_zero_disjoint_geometricallyIrreducibleFibreLocus`, `Algebra.exists_ne_zero_disjoint_geometricallyIrreducibleFibreLocus_of_not_irreducibleSpace`, `Algebra.exists_ne_zero_forall_not_mem_geometricallyIrreducibleFibreLocus_of_free`, `Algebra.forall_not_mem_geometricallyIrreducibleFibreLocus_of_subsingleton`, `Algebra.isConstructible_geometricallyIrreducibleFibreLocus_of_goodGeneric`, `Algebra.not_isNilpotent_one_tmul_of_comap_eq`, `Algebra.not_mem_geometricallyIrreducibleFibreLocus_comap`, `Algebra.not_mem_geometricallyIrreducibleFibreLocus_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
