# Local gluing of relative pseudo-coherence for the algebra module

Module `StacksFrontier.Homology.PseudoCoherent.Relative.TowerModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If A is finite type over R and a family of elements aᵢ of A indexed by a finite type generates the unit ideal, `moduleRelativelyPseudoCoherentFrom_of_span_eq_top` deduces relative m-pseudo-coherence of A as an A-module from the same property of each localization A[1/aᵢ] as a module over itself, still relative to R. The proof applies the finite-cover criterion for relative pseudo-coherence to A in degree zero, identifying the derived localization of A in degree zero with A[1/aᵢ] in degree zero by flatness of localization, and transports along that isomorphism with `relativelyPseudoCoherentFrom_of_iso`.

`derivedExtensionIsoOfExact` identifies derived extension of scalars with the functor induced by an exact extension of scalars, and `derivedExtensionScalarsSingleIsoOfFlat` gives, for a flat finite-type A-algebra B that is relatively pseudo-coherent over A as a module over itself, the derived extension of scalars of a module M in degree zero as B ⊗[A] M in degree zero. The module docstring also announces that flat extension of scalars preserves relative pseudo-coherence of modules; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/TowerModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `PseudoCoherence.tensorProduct_preserves_relativelyPseudoCoherent_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
