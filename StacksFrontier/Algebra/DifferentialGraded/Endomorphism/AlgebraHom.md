# From a left DG action to an endomorphism-algebra homomorphism

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.AlgebraHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a differential graded algebra over a commutative ring R, `M` a cochain complex of R-modules in the universe of R, and `E : EndomorphismDGA M` a DG algebra `E.algebra` with R-linear identifications `E.cochainEquiv n` of its degree-n part with the cochains `Cochain M M n`, compatible with unit, product and differential.

- `CochainComplex.EndomorphismDGA.ofLeftAction` converts a left DG action on `M` to a DG algebra homomorphism A ⟶ E.algebra. In each degree `componentMap` transports the action through the inverse cochain identification. These component maps extend by the direct sum grading to `toLinearMap` and `toAlgHom`. Compatibility with the unit, multiplication and differential follows from the action laws on homogeneous inputs and then from additivity and the direct sum decomposition.
- `toLeftAction` restricts a DG algebra homomorphism to the homogeneous pieces (`homComponentMap`) and then uses the forward cochain identification. Its action laws come from preservation of multiplication, unit and differential.
- `ofLeftAction_cochainEquiv` identifies the reconstructed homogeneous cochain with the original action, and `toAlgHom_toLeftAction` proves the round trip from a homomorphism on its underlying algebra map. The file also supplies extensionality for actions on homogeneous elements (`DifferentialGradedAlgebra.LeftAction.ext_action`) and for DG algebra homomorphisms on underlying algebra maps (`hom_ext`). These are separate constructions and formulas, not a bundled equivalence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/AlgebraHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
