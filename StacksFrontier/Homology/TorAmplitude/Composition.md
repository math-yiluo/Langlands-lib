# Tor amplitudes add under tensor with change of rings

Module `StacksFrontier.Homology.TorAmplitude.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebra `A → B` of commutative rings in one universe, `hasTorAmplitudeIn_derivedTensor` takes complexes `K`, `L` of `B`-modules: if `K` has Tor amplitude in `[a, b]` over `B` and `L`, restricted to `A`, has Tor amplitude in `[c, d]` over `A`, then the restriction to `A` of their derived tensor product over `B` has Tor amplitude in `[a + c, b + d]` (Tag 0B66).

The theorem is stated for arbitrary certified bifunctors `TA`, `TB` (`DerivedTensorProduct`, with comparisons at pairs of K-flat complexes), with Tor amplitude taken against `derivedTensoringOfCertified`, which tensors on the right with a module in degree zero. Over `B` it also assumes `comparisonB` and `isLeftDerivedB`, certifying tensoring with each `B`-module in degree zero as a total left derived functor; `hasTorAmplitudeIn_iff_hasTorAmplitude` translates between the two amplitude predicates.

The proof replaces `K` by a complex of flat modules in degrees `[a, b]` and `L` by a K-flat resolution, so the derived tensor is the ordinary tensor of the two. Testing against a projective resolution of an `A`-module, the projection formula moves the test across the ring map, and an induction on the finitely many nonzero columns of the tensor bicomplex adds the bounds.

The module docstring also announces the bound for restriction of scalars along a ring map of finite Tor dimension (Tag 066K) and a variant of the tensoring datum with a free module universe, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 22 are kept. The 2 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.derivedTensoringOfCertifiedGeneral`, `StacksDraft.TorAmplitude.hasTorAmplitudeIn_restrictScalars_of_torDimensionLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
