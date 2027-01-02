# Proof of the central index formula via cocenters

`cocenterTamagawaIndex` applies `CentralSequence.cocenters` to replace the given central extension by one of tori. Both cocenter maps quotient by the same simply connected derived subgroup. Choose positive connected orders on the cocenters by `CentralSequence.exists_order`. They equal the given orders by `CocenterIntegration.order_eq`.

The restriction index agrees by `characterIndex_cocenter`. The lifting indices agree by `liftingIndex_of_injective` using `CocenterIntegration.shaMap_injective` for the middle group. The adelic indices agree by `adelicIndex_cocenter`. Substituting all three equalities reduces positivity and the product identity to `torusTamagawaIndex`.
