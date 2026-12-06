# The symmetric algebra and its relative projective spectrum

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.Scheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module E on a scheme X, `Stacks.SymGraded.symmetricAlgebra_mul_unit` says that images of sectionwise homogeneous elements multiply as their product under the sheafification unit. `isCommutative_symmetricAlgebra` transports sectionwise commutativity to the sheaf algebra, and `vanishesInNegativeDegrees_symmetricAlgebra` uses local representability by sectionwise elements to show that every section in negative degree is zero.

`IsQuasicoherentPieces` requires quasi-coherence of every homogeneous piece; it suffices to check their restrictions to all affine opens (`isQuasicoherentPieces_of_restrict_affineOpens`). Under that hypothesis, `schemeSheafGradedAlgebra` packages the commutative nonnegatively graded algebra and `schemeProjectiveBundle` takes its relative Proj over X, with projection `schemeProjectiveBundleToBase`. Quasi-coherence of the pieces is an input of the construction.

The module docstring also announces results on the degree-one generator, the pieces, the unit and the charts of the bundle that are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.3.1 | `schemeProjectiveBundle` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Scheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.pairwiseCommutes_symmetricAlgebraGen`, `Stacks.SymGraded.schemeProjectiveBundle_chart_transition`, `Stacks.SymGraded.schemeProjectiveBundle_isPullback`, `Stacks.SymGraded.schemeSheafGradedAlgebra_mul_app`, `Stacks.SymGraded.schemeSheafGradedAlgebra_piece`, `Stacks.SymGraded.symmetricAlgebra_one_eval`, `Stacks.SymGraded.symmetricAlgebra_piece`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
