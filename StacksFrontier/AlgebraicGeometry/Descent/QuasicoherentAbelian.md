# Colimits of quasi-coherent modules on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Descent.QuasicoherentAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `tildeEquivInverseCompTilde` identifies the inverse of the equivalence `tildeEquiv` followed by the associated-sheaf functor M ↦ M^~ with the inclusion of quasi-coherent modules on Spec R. `isQuasicoherent_colimit` shows that the colimit, taken in all modules on Spec R, of a diagram of quasi-coherent modules indexed by a small category in the universe of R is quasi-coherent. The proof transports the diagram to R-modules through that equivalence and uses that M ↦ M^~ preserves colimits, being a left adjoint; the colimit is then isomorphic to an associated sheaf. `isQuasicoherent_sigmaObj` specializes this to coproducts indexed by a type in that universe. The module docstring also announces the case of cokernels, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/QuasicoherentAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Descent.isQuasicoherent_cokernel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
