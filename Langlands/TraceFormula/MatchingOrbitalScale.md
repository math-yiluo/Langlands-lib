# The scale in the matching of orbital integrals through triple decompositions

All groups are locally compact, Hausdorff, second countable topological groups with Borel
σ-algebras. Let `D : (L₁ × L₂) × J ≃ G` and `D' : (L₁' × L₂') × J' ≃ G'` be isomorphisms of
topological groups, `ψ : J ≃ J'` an isomorphism of topological groups, and let `μ₁`, `μ₂`,
`μ₁'`, `μ₂'`, `μG`, `μG'` be right invariant Haar measures on `L₁`, `L₂`, `L₁'`, `L₂'`, `G`,
`G'`.

`exists_orbitalMatchingScale` proves that there is a constant `κ > 0` (an element of `ℝ≥0`
different from zero), depending only on these data, with the following property. Let
`δ ∈ G`, `δ' ∈ G'`, with components `(δ₁, δ₂, δ_J)` and `(δ₁', δ₂', δ_J')` in the
decompositions. Let `Ψ₁`, `Ψ₂` be isomorphisms of topological groups between the centralizers
of `δᵢ` and `δᵢ'`, and let `x ∈ J` satisfy `ψ (x⁻¹ δ_J x) = δ_J'`. Assume the centralizers of
`δ₁`, `δ₂` and `δ_J` are commutative. If `f₁`, `f₁'` match at `δ₁`, `δ₁'` through `Ψ₁` for the
measures `μ₁`, `μ₁'` and `f₂`, `f₂'` match at `δ₂`, `δ₂'` through `Ψ₂` for `μ₂`, `μ₂'`
(`OrbitalMatchingVia`), then for every function `W'` on `J'` the functions

`y ↦ f₁(y₁) f₂(y₂) W'(ψ y_J)` on `G` and `y ↦ κ · f₁'(y₁) f₂'(y₂) W'(y_J)` on `G'`

match at `δ`, `δ'` for the measures `μG`, `μG'` through
`tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃`, where `Ψ₃` is conjugation by `x`
(`twistedCentralizerConj`) followed by the restriction of `ψ` to the centralizers
(`centralizerContinuousMulEquiv ψ hx`).

The constant is returned with the measures that define it: `exists_orbitalMatchingScale` also
gives Haar measures `μ_J` on `J` and `μ_J'` on `J'` such that `μG` is the image of
`(μ₁ × μ₂) × μ_J` under `D`, `μG'` is the image of `(μ₁' × μ₂') × μ_J'` under `D'`, and the image
of `μ_J` under `ψ` is `κ • μ_J'`.

Proof. By `productHaarNormalization` there are right invariant Haar measures `μ_J` on `J` and
`μ_J'` on `J'` such that `μG` is the image of `(μ₁ × μ₂) × μ_J` under `D` and `μG'` the image of
`(μ₁' × μ₂') × μ_J'` under `D'`. By uniqueness of right Haar measure
(`exists_eq_smul_of_isMulRightInvariant`) the image of `μ_J` under `ψ` is `κ • μ_J'`. Then
`orbitalMatchingVia_of_equiv` gives the matching of `W' ∘ ψ` and `κ · W'` at `x⁻¹ δ_J x` and
`δ_J'`, `OrbitalMatchingVia.of_conj` moves it to `δ_J`, and `OrbitalMatchingVia.prod₃`
assembles the three factors.

## Subgroups

`map_tripleCentralizerEquiv_subgroupOf` (for groups with topologies, no further hypothesis).
Let `Γ ≤ G`, `Γ' ≤ G'` be subgroups, `Ψ₁`, `Ψ₂`, `Ψ₃` isomorphisms between the centralizers of
the three components of `δ` and `δ'`, and `R` a relation between `G` and `G'` such that for
`R c c'` the components of `c'` in the decomposition `D'` are the images under `Ψ₁`, `Ψ₂`,
`Ψ₃` of the components of `c` in the decomposition `D`. If every element of `Γ` centralizing
`δ` is related to an element of `Γ'`, and every element of `Γ'` centralizing `δ'` is related
to an element of `Γ` centralizing `δ`, then `tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃` maps
`Γ ∩ Z(δ)` onto `Γ' ∩ Z(δ')`. It follows from `tripleCentralizerEquiv_apply`.

`mem_centralizer_triple_iff` and `component_centralizers_commutative`: an element
`D ((p₁, p₂), p_J)` centralizes `δ` exactly when each `pᵢ` centralizes the corresponding
component of `δ`; hence, if the centralizer of `δ` is commutative, so are the centralizers of
its three components.

## The orbital comparison

`exists_orbitalIntegralScale` (with `G'` also second countable) combines the three results.
For the constant `κ` above: let `δ`, `δ'`, `Ψ₁`, `Ψ₂`, `x` be as in
`exists_orbitalMatchingScale`, with matching local factors, and let the centralizer of `δ` be
commutative. Let `Γ ≤ G` and a discrete `Γ' ≤ G'` be subgroups whose elements centralizing
`δ` and `δ'` are related, in both directions, by a relation `R` satisfying the componentwise
condition of `map_tripleCentralizerEquiv_subgroupOf` for `Ψ₁`, `Ψ₂` and
`Ψ₃ = (conjugation by x) ; ψ`. Then for all right invariant measures on the centralizers of
`δ` and `δ'` that are finite on compact sets and positive on open sets, all quotient measures
compatible with them and with `μG`, `μG'`, and all quotient measures on
`(Γ ∩ Z(δ)) \ Z(δ)` and `(Γ' ∩ Z(δ')) \ Z(δ')` compatible with the counting measures that
have the same finite total mass,

`orbitalIntegral δ ν (f₁ ⊗ f₂ ⊗ (W' ∘ ψ)) = orbitalIntegral δ' ν' (κ · f₁' ⊗ f₂' ⊗ W')`.

`exists_orbitalIntegralScale` returns, with `κ`, the same Haar measures `μ_J`, `μ_J'` and the
same three identities between measures as `exists_orbitalMatchingScale`.

It follows from `exists_orbitalMatchingScale`, `map_tripleCentralizerEquiv_subgroupOf` and
`OrbitalMatchingVia.orbitalIntegral_eq_of_covolume`.

## Origin

The results are derived in the Library; they are not quoted from a source. In the global trace
comparison of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, §B.1.a (printed p. 78), the Haar measures on the two groups and on the
centralizers are chosen compatible (conventions of §A.1.a, printed pp. 41–42). The orbital
integrals of corresponding functions are then equal. Here the Haar measures are normalized
independently, and the constant `κ` compares them. It is fixed before the elements, the local
isomorphisms and the functions, so a single constant serves for all orbital integrals.
