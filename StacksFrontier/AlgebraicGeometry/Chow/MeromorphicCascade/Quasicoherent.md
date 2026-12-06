# Quasi-coherence of an invertible module on a scheme

Module `StacksFrontier.AlgebraicGeometry.Chow.MeromorphicCascade.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf L on a scheme X, `Stacks.Divisors.isQuasicoherent_of_isInvertible` gives quasi-coherence. The proof converts the invertibility predicate and applies the finite local freeness criterion of rank one to the underlying ringed space, whose structure-sheaf stalks are local. Its locally free data then supply a quasi-coherent presentation with no relations. It is registered as an instance and does not require X to be integral or Noetherian. The module docstring also lists a lemma converting the invertibility hypothesis between two spellings; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/MeromorphicCascade/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Divisors.isInvertible_presheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
