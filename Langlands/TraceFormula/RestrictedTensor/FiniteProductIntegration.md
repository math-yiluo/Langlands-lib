# Integration over a finite product of local groups

`integrate_finProduct`. Let `L i`, for `i < n`, be second countable topological spaces with
group structures, with their Borel measurable structures and σ-finite measures `μ i`. Let `π`
be an action of the product group `∏ i, L i` on a complex Banach space by norm-preserving
bounded operators with continuous orbit maps, and let `f i : L i → ℂ` be arbitrary weights.
Then, for the product measure `Measure.pi μ` and the operator `integrate` of the module
`ProductIntegration` (the integrated operator of an integrable weight, and `0` for a
nonintegrable one),

`integrate (Measure.pi μ) π (z ↦ ∏ i, f i (z i)) = ∏_{i < n} integrate (μ i) (π ∘ ιᵢ) (f i)`,

where `ιᵢ = MonoidHom.mulSingle L i` inserts the coordinate `i` and the product of operators
on the right is taken in increasing order of `i` (`List.finRange n`).

Proof: induction on `n`. For `n = 0` the product measure is the Dirac measure at the unique
point, so the left side is the identity, as is the empty product. For `n + 1`, the
isomorphism of topological groups `L 0 × ∏_{i < n} L (i + 1) → ∏ i, L i` carries the product
of `μ 0` and the product measure of the remaining factors to `Measure.pi μ`
(`measurePreserving_piFinSuccAbove`). The change of variables `integrate_equiv` and the
two-factor formula `integrate_prod` split off the coordinate `0`, and the induction hypothesis
applies to the action of the remaining factors.
