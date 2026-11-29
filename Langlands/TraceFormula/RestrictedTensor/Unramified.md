# Rank-one endomorphisms and unit places

## Local part

Let `ρ` be a complex smooth representation of a locally profinite group `Gv` (a Hausdorff,
locally compact, totally disconnected topological group) on `V`.

`exists_ne_zero_of_isIrreducible`: an irreducible representation has a nonzero vector (the
bottom and top subrepresentations differ).

`exists_isRankOneAt`: if `K` is a compact open subgroup and `u ≠ 0` is `K`-fixed, there is a
linear functional `ψ` that is right `K`-invariant (`ψ (ρ k v) = ψ v` for `k ∈ K`) with
`ψ u = 1`; that is, `IsRankOneAt ρ K ψ u` holds (`u` is `K`-fixed and `ψ` is right
`K`-invariant) and `ψ u = 1`. Proof: choose `χ` with `χ u ≠ 0` and put
`ψ = (χ u)⁻¹ · χ ∘ e_K`, where `e_K` is the Hecke action of the normalized indicator of `K`
for a Haar measure; `e_K` fixes `u` and is unchanged by right translation by `K`
(`heckeAction_normalizedIndicator_translate`).

`exists_rankOne_of_ne_zero`: if `V` has a nonzero vector `v`, there exist a compact open
subgroup `K`, a functional `ψ` and a vector `u` with `IsRankOneAt ρ K ψ u` and `ψ u = 1`. The
conclusion quantifies `K`, `ψ` and `u` existentially and asserts no relation between `u` and
`v`. The proof chooses `u = v` and, for `K`, a compact open subgroup inside the stabilizer of
`v`, which exists because `ρ` is smooth and `Gv` is locally profinite; it then applies
`exists_isRankOneAt`.

`smulRight_eq_heckeAction_of_finrank_eq_one`: if `K` is a compact open subgroup, `V^K` is
one-dimensional and `IsRankOneAt ρ K ψ u` with `ψ u = 1`, then `ψ ⊗ u` (`v ↦ ψ v · u`) equals
the Hecke action of the normalized indicator of `K` for a Haar measure on `Gv`. Indeed `e_K v = c · u` for some scalar `c`, and
`ψ v = ψ (e_K v) = c` because `ψ` is right `K`-invariant.

`heckeAction_mul_smulRight`, `smulRight_mul_heckeAction`: `e_K ∘ (ψ ⊗ u) = ψ ⊗ u` and
`(ψ ⊗ u) ∘ e_K = ψ ⊗ u` when `K` is a compact open subgroup and `IsRankOneAt ρ K ψ u`.

`IsRankOneAt.isSmoothFiniteRank`: if `K` is compact and `IsRankOneAt ρ K ψ u`, then `ψ ⊗ u`
satisfies `IsSmoothFiniteRank`.

## Adelic part

Let `F` be a number field, `G` an affine group scheme locally of finite type over `F`, `U v`
compact open subgroups of `G(F_v)` for the finite places `v`, `μp v` Haar measures on `G(F_v)`, and `π` an
action of `G(𝔸_F)` by isometries on a complex Hilbert space `E` with continuous orbit maps.
Let `ρ p` be smooth representations of `G(F_p)` whose occurrences in `E` (along the inclusion
`ofPlace` of `G(F_p)` into `G(𝔸_F)`) separate operators.

`continuous_ofPlace_orbit`: the orbit maps `y ↦ π (ofPlace p y) x` are continuous.

`ofPlace_act_comm`: for distinct finite places `p ≠ q`, the operators `π (ofPlace p g)` and
`π (ofPlace q h)` commute (the two adelic points commute, since `ofPlace q h` lies in the
subgroup of adelic points that are trivial at `p`).

`localOperator_unit`: the local operator at `q` of the Hecke action of the normalized indicator
of `U q` is the place projection `placeProjection U π q` (the orthogonal projection onto the
`U q`-fixed vectors). Both are the integrated action of the normalized indicator: the place
projection by `placeProjection_eq_heckeOperator`, the local operator of an integrated action by
`localOperator_integratedAction`.

`localProd_insert_comp_tailProjection`: for `q ∉ S`, Hecke endomorphisms `z p` (`p ∈ S`) and
`z q = e_{U q}` the normalized-indicator action,

`localProd (insert q S) z ∘ E_{insert q S} = localProd S z ∘ E_S`,

where `E_S = tailProjection U π S` is the orthogonal projection onto the vectors fixed by
`compactTail U S` (the adelic points with trivial archimedean component, trivial components at
the places of `S`, and components in `U v` at the other finite places `v`). Proof: reorder `insert q S` to
`q :: S` (`localProd_perm`), move the `q`-factor
`Y_q (e_{U q})` past `localProd S z` (`localOperator_comp_localProd`), identify it with the place
projection at `q` (`localOperator_unit`), and use `E_S = P_q ∘ E_{insert q S}`
(`tailProjection_eq_placeProjection_comp`).

`localProd_comp_tailProjection_of_subset`: if `S ⊆ S'`, `z p` is a Hecke endomorphism for
`p ∈ S`, and `z p = e_{U p}` for `p ∈ S' \ S`, then
`localProd S' z ∘ E_{S'} = localProd S z ∘ E_S`. Induction on `S' \ S` using the previous
statement.
