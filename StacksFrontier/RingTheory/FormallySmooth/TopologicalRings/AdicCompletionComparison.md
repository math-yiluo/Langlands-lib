# Uniform completion and algebraic adic completion

Module `StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.AdicCompletionComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R` with its `I`-adic topology, the uniform completion `UniformSpace.Completion R` is identified with the algebraic completion `AdicCompletion I R`, compatibly with the canonical maps from `R`.

In the namespace `AdicCompletionBridge`, the quotients `R ⧸ (I ^ n • ⊤)` get the discrete topology and uniformity, and `AdicCompletion I R` gets the subtype uniformity from their product. It is T₀ and complete, since its underlying set `adicCompletionSet` is closed in the product. For a uniform additive group `R` whose topology is `I`-adic (`IsAdic I`), `of_isUniformInducing` and `of_denseRange` show that `AdicCompletion.of I R` is uniform inducing with dense range, so `adicAbstractCompletion` is an `AbstractCompletion` of `R`. Comparison of abstract completions gives `adicCompletionEquiv` and `adicCompletionEquivInv`; `adicCompletionRingEquiv` is the resulting ring isomorphism `Completion R ≃+* AdicCompletion I R`, and `adicCompletionRingEquiv_coe` says it sends `↑a` to `AdicCompletion.of I R a`.

`uniformCompletionRingEquiv I` is the same equivalence with the `I`-adic structure installed by `WithIdeal`. Its lemmas match the canonical maps from `R` (`uniformCompletionRingEquiv_coe`, `uniformCompletionRingEquiv_comp_coeRingHom`) and the extensions of `I` (`uniformCompletionRingEquiv_map_ideal`).

Properties of `AdicCompletion` transfer along this equivalence:

- `isNoetherianRing_uniformCompletion`: the completion of a Noetherian ring is Noetherian, for every ideal `I`.
- `isAdicComplete_uniformCompletion`: for `I` finitely generated, the completion is adically complete for the extension of `I`.
- `isLocalRing_uniformCompletion`, `maximalIdeal_uniformCompletion_eq_map` and `isAdicComplete_maximalIdeal_uniformCompletion`: for a local ring whose maximal ideal is finitely generated, the completion at the maximal ideal is local, its maximal ideal is the extended one, and it is complete for that ideal.
- `faithfullyFlat_coeRingHom`: for `R` Noetherian and `I ≤ Ring.jacobson R`, the canonical map `R →+* Completion R` is faithfully flat.

The module docstring also lists `AdicCompletionBridge.adicCompletionRingHomeomorph`, which this file does not contain.

## References

The comparison prepares for Tag 07ED. The transferred results refer to Tag 0316 for Noetherianity, Tag 05GG for adic completeness, and Tag 00MC for faithful flatness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/AdicCompletionComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 31 are kept. The 6 left out are not needed by the results for which the extract is made: `AdicCompletionBridge.adicCompletionRingHomeomorph`, `AdicCompletionBridge.continuous_adicCompletionRingEquiv`, `AdicCompletionBridge.continuous_adicCompletionRingEquiv_symm`, `AdicCompletionBridge.uniformContinuous_adicCompletionRingEquiv`, `AdicCompletionBridge.uniformContinuous_adicCompletionRingEquiv_symm`, `isLocalHom_coeRingHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
