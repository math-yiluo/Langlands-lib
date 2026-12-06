# Local lifts of cohomology generators through cycles

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.CyclesLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The cycle comparison for a functor preserving left homology is compatible with the map into cycles. For exact functors the comparison on homology commutes with the quotient from cycles, so a map onto cohomology can be tested after transporting both maps through the comparison isomorphisms.

For a cochain complex K of module sheaves, `exists_local_epi_comp_homologyπ_of_isFiniteType_homology` shows that if Hᵖ(K) is of finite type then near each point a direct summand of a finite free sheaf maps to the cycles so that its composite to Hᵖ is epi. Choose finitely many local generators and shrink the neighbourhood so that the generators lift through the quotient from cycles. The restriction comparison preserves the resulting epi.

`isPseudoCoherentComplexFrom_of_isFiniteType_homology` combines this local cycle-lifting condition with vanishing in every degree above p to obtain p-pseudo-coherence of the complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/CyclesLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
