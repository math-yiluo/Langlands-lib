# Acyclicity of degreewise pullback on K-flat acyclic complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.AcyclicityOfDegreewisePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed topoi `f : RingedToposSiteHom X Y` (all universes equal), with the hypotheses that `f.u` is a morphism of sites and that pullback preserves short exact sequences whose third term is flat (`PullbackPreservesShortExact`, a hypothesis of every result here), degreewise pullback sends an acyclic K-flat complex with flat terms to an acyclic complex: this is `acyclic_pullbackComplex_of_kFlat_of_acyclic`. For an acyclic K-flat complex with flat terms the cycles are flat (Tag 0G7C); the short exact sequences `0 ⟶ Zⁿ ⟶ Kⁿ ⟶ Zⁿ⁺¹ ⟶ 0` remain exact after pullback, and a complex whose cycles sequences stay short exact has acyclic image. The step from flat cycles is `acyclic_pullbackComplex_of_isFlat_cycles`, which needs only an acyclic complex with flat cycles. This gives the resulting acyclicity without using enough points of the topos.

The file also gives the step from acyclicity to inversion of quasi-isomorphisms on the K-flat class, `pullbackInvertsQuasiIso_isKFlat_of_pullbackPreservesShortExact`, which yields `PullbackInvertsQuasiIso f IsKFlat` for a morphism of sites by a formal mapping-cone reduction proved elsewhere.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/AcyclicityOfDegreewisePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
