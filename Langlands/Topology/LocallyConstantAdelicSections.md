# Local constancy from separating reductions

`isLocallyConstant_of_separatingReductions` gives a criterion for local
constancy on a preimage `q⁻¹ O` of an open `O ⊆ Y` under a continuous map
`q : X × G → Y`. Here `X` is a locally connected space and `G` a topological
group with an open subgroup `U`.

A function `f` on `q⁻¹ O` is locally constant if:

- (right invariance) `f (x, g k) = f (x, g)` whenever both points lie in
  `q⁻¹ O` and `k ∈ U`;
- (separation) there is a sequence of locally constant functions `r n` on
  `q⁻¹ O` such that two points with the same `G`-coordinate and the same
  values of every `r n` have the same value of `f`.

The proof fixes a point `(x, g)`. Local connectedness gives a connected open
neighbourhood `N` of `x` with `N × {g}` inside `q⁻¹ O`. Each `r n` is
constant on the connected slice `N × {g}`, so by separation `f` is constant
there. Right invariance then extends this to the open set `N × gU` intersected
with `q⁻¹ O`.

The criterion is designed for the Betti frame of a Shimura level. There `X`
is the archimedean domain, `G` the finite-adelic group and `U` a compact open
level, and the functions `r n` are reductions of lattice-valued sections
modulo powers of `ℓ`. This module itself states only the general criterion.
