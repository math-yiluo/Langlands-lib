# Cochains vanishing on small simplices

This module proves the cochain form of the theorem of small simplices (Hatcher,
*Algebraic Topology*, Proposition 2.21), for the singular chains of
`Langlands.Topology.SingularChain`.

## Statement

Let `𝒰 : Set (Set Y)` be a family of open sets covering a topological space `Y`.
A singular simplex `σ` is `𝒰`-small (`IsSmall 𝒰 σ`) if `Set.range σ` lies in a
member of `𝒰`. Cochains with values in an abelian group `M` are functions
`C(simplex k, Y) → M`, and `cobd k c σ` is the alternating sum of the values of
`c` on the faces `σ ∘ face i` (`cobd_apply`).

`exists_cobd_eq` states: if `c : C(simplex (k + 1), Y) → M` satisfies
`cobd (k + 1) c = 0` and vanishes on all `𝒰`-small simplices, then there is
`b : C(simplex k, Y) → M` that vanishes on all `𝒰`-small simplices and satisfies
`cobd k b = c`.

## The Lebesgue condition

The sup-norm distance on weights from `Langlands.Topology.AffineChainMesh` is
used. A singular `n`-simplex `σ` satisfies `Leb 𝒰 σ m` if for every point `x` of
the standard simplex there is `U ∈ 𝒰` such that `σ` maps every point at distance
at most `(n / (n + 1)) ^ m` from `x` into `U`.

* `leb_zero_of_isSmall`: a small simplex satisfies the condition of order `0`.
* `Leb.mono`: the condition is monotone in `m`.
* `Leb.comp_face`: the condition passes to faces. The face maps do not increase
  distances (`norm_coords_map_sub_le`), and `k / (k + 1) ≤ (k + 1) / (k + 2)`.
* `exists_leb`: every simplex satisfies the condition of some order. The open sets
  `σ ⁻¹' U` are traces of open sets of the weight space
  `Fin (n + 1) → ℝ`, through the embedding by weights. The image of the standard
  simplex there is compact. `lebesgue_number_lemma_of_metric` gives a Lebesgue
  number `δ`, and `(n / (n + 1)) ^ m < δ` for large `m`.
* `SSd_iterate_mem_smallChains`: if a singular `k`-simplex `σ` satisfies
  `Leb 𝒰 σ m`, the `m`-fold subdivision of `[σ]` lies in `smallChains 𝒰 k`, the
  chains supported on small simplices. Each of its simplices is `σ ∘ aff w` with
  `w` of mesh at most `(k / (k + 1)) ^ m`
  (`SSd_iterate_single`, `mesh_of_mem_supported_sd_iterate`, `mesh_vert`). Its
  image therefore lies in the member of `𝒰` attached to the vertex `w 0`
  (`norm_sub_of_mesh`).
* `ST_mem_smallChains`: the homotopy `ST` preserves chains of small simplices.

## The primitive

`D k m = ∑_{j < m} ST k ∘ (SSd k) ^ j` satisfies
`sbd ∘ D m + D m ∘ sbd = id - SSd ^ m` (`sbd_D`), by `sbd_ST` and `sbd_SSd`.
`linearCombination_sbd` expresses the evaluation of a cochain on a boundary as the
evaluation of its coboundary.

In the proof of `exists_cobd_eq`, `ord τ` is the least `m` with `Leb 𝒰 τ m`
(`Nat.find`), and `b τ` is the value of `c` on `D k (ord τ) [τ]`. If `τ` is small,
`ord τ = 0` and `b τ = 0`. For a `(k + 1)`-simplex `σ`, `sbd_D` writes `[σ]` as
`SSd ^ (ord σ) [σ] + sbd (D (ord σ) [σ]) + D (ord σ) (sbd [σ])`. The first term
consists of small simplices, on which `c` vanishes. On the second, `c` vanishes
because `cobd (k + 1) c = 0`. The third term is the alternating sum of the
`D (ord σ) [σ ∘ face i]`. Since `ord (σ ∘ face i) ≤ ord σ` (`Leb.comp_face`), and
the additional terms of `D` consist of small simplices (`linearCombination_D_eq`),
the value of `c` on it equals `cobd k b σ`.
