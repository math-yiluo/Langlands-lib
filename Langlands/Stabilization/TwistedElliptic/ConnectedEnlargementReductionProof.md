# Proof of the reduction of the connected enlargement of IV.2

`connectedEnlargementReduction` proves `ConnectedEnlargementReductionStatement`
(module `ConnectedEnlargementReduction`): the descent of the stable centralizer
of a semi-special point, the five inputs of IV.1 in the module
`TorusResolutionSteps` and `StableModelGenerationStatement` imply
`ConnectedEnlargementStatement`.

## Proof

Let `q` be a special point of a twisted inner form `D` of the quasi-split chart
`L`. By definition (`TwistedInnerForm.IsSpecialPoint`) it is the point of a
special L-pair `A`, and a special pair is semi-special (`LPair.Special`); in
particular \(q\theta^*\) preserves a geometric Borel pair, the first component
of `QuasiSplitChart.SemiSpecial`.

1. `SemiSpecialDescentStatement` applied to the semi-special point gives a
   `StableModel L q`.
2. For a model `M`, `StableModel.torusResolution_nonempty` (module
   `StableModelResolution`) gives a `TorusResolution M.i` from the five inputs
   of IV.1 and the preserved Borel pair.
3. For a resolution `R`, `enlargement_nonempty` (module `CentralEnlargement`)
   gives an `Enlargement M R`. Its three hypotheses are: connected reductivity
   of the identity component of the model, from
   `StableModel.identityComponent_reductive` (module `StableModelResolution`,
   by `StableIdentityReductiveStatement` over the algebraic closure); and the
   two parts of `StableModelGenerationStatement` for `M`.
