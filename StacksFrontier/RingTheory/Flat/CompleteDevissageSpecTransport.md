# Transport of complete dévissage along ring isomorphisms

Module `StacksFrontier.RingTheory.Flat.CompleteDevissageSpecTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CompleteDevissage.ofRingEquiv` transports a complete dévissage along compatible isomorphisms `R ≃+* R'` and `S ≃+* S'` and an additive equivalence `N ≃+ N'` intertwining the structure maps and the actions. The prime on the old base is the contraction of the prime on the new base. `NonemptyCompleteDevissageAt.ofRingEquiv` transports the pointed data at corresponding primes `q` and `q'` of `S` and `S'`. `CompleteDevissageAt.ofRingEquiv` and `nonempty_completeDevissageAt_ofRingEquiv` also allow the empty case.

The stage rings, modules and ring maps are unchanged, with the base action transported. `AlgebraicGeometry.GeometricallyIrreducible.postcomp` preserves geometric irreducibility under postcomposition by an isomorphism; `PurelyTranscendental.of_ringEquiv_base` preserves pure transcendence under the compatible base-field isomorphism. `Ideal.residueFieldRingEquivOfRingEquiv` and `Ideal.fiberRingEquivOfRingEquiv` identify the residue fields and the fibre rings, with the latter equivalence compatible with the stage algebra. `TensorProduct.congrRingEquiv` thus gives compatible maps on fibre modules. The homeomorphism of spectra carries their supports and local dimensions to one another, as recorded in `mem_support_fiber_iff` and `topologicalKrullDimAt_support_fiber_eq`; `Algebra.relativeDimension_eq_of_ringEquiv` identifies relative dimensions by comparing the inverse images of corresponding base points. The primed data lie in the same universes as the unprimed ones. The module docstring also lists `Algebra.FiniteType.of_ringEquiv`, which is not in this file. See [Stacks 05HX](https://stacks.math.columbia.edu/tag/05HX) and [05HZ](https://stacks.math.columbia.edu/tag/05HZ).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissageSpecTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 25 are kept. The 3 left out are not needed by the results for which the extract is made: `Algebra.FiniteType.of_ringEquiv`, `PrimeSpectrum.comap_preimage_singleton_eq_of_ringEquiv`, `topologicalKrullDim_congr_set`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
