# A principal-open cover of the complement of a zero locus

Module `StacksFrontier.RingTheory.LocalCohomology.MappingConeH0.Cover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` generate the ideal `I` of a commutative ring `R` (`Ideal.span (Set.range f) = I`). `mem_complementZeroLocus_iff`: a prime lies in the complement of `V(I)` exactly when some `f i` lies outside it. Accordingly `complementZeroLocus_eq_iSup_basicOpen` identifies the complement with the union `⨆ i, D(f i)` of the principal opens of the generators. `moduleSectionsCongr` transports the module of locally fractional sections of `M` across an equality of opens, as an `R`-linear equivalence whose two directions are restriction maps. The sheaf-axiom equivalence for this cover, announced in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/MappingConeH0/Cover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.moduleSectionsComplementCoverEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
