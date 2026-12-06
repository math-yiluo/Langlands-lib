# Quasi-coherence from an open cover

Module `StacksFrontier.AlgebraicGeometry.Descent.ZariskiQuasicoherentDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a module on a scheme S and Wᵢ a family of opens with ⨆ᵢ Wᵢ = ⊤. `isQuasicoherent_of_restrict_openCover` proves M quasi-coherent if its restriction to each Wᵢ is quasi-coherent. The proof refines the cover by the affine opens contained in some Wᵢ. Restriction to a smaller open preserves quasi-coherence, so on each affine of the refinement the restriction has a global presentation. These presentations and the refined cover give quasi-coherence on S. The cover need not be finite or affine.

The module docstring also announces descent of quasi-coherence along Zariski covering families and the two halves of Tag 023E; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/ZariskiQuasicoherentDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ZariskiEssSurjToDescentDataOpens`, `AlgebraicGeometry.essSurj_toDescentData_zariski`, `AlgebraicGeometry.isEffective_of_zariskiEssSurjToDescentDataOpens`, `AlgebraicGeometry.isOpenImmersion_and_exists_mem_range_of_mem_zariskiPrecoverage`, `AlgebraicGeometry.isQuasicoherent_of_zariskiCovering`, `AlgebraicGeometry.nonempty_fullyFaithful_canonicalDescentFunctor_zariski`, `AlgebraicGeometry.sieve_generate_opensRangeSet`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
