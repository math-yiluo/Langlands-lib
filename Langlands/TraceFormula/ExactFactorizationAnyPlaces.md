# The factorized trace of a summand for an arbitrary finite set of places

Module `Langlands.TraceFormula.ExactFactorizationAnyPlaces`.

## Setting

`F` is a number field, `G` a connected reductive group scheme over `F`, `U p` compact open
subgroups of the `G(F_p)` at the finite places, `μp p` Haar measures on the `G(F_p)`, `μinf` a
Haar measure on `G(F_∞)`, and `P` a complete subspace of the canonical `L²([G])`. Local data
for `P` are given: admissible representations `ρ p` of the `G(F_p)` and a norm-preserving
representation `σ` of `G(F_∞)` on a Hilbert space.

For a finite set `S` of finite places, a function `f_∞` on `G(F_∞)` and locally constant
compactly supported functions `f_p` on the `G(F_p)`, the restricted tensor product is

`f(x) = f_∞(x_∞) ∏_{p ∈ S} f_p(x_p)` if `x_p ∈ U p` for all `p ∉ S`, and `f(x) = 0` otherwise.

The last clause of `GroupSchemeL2ExactRestrictedTraceFactorizationStatement` gives, for an
irreducible `P`, a finite set `Ebad` and a constant `c` such that for every `S ⊇ Ebad`

`tr (R(f) | P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)`,

whenever `σ(f_∞)` and the compression of `R(f)` to `P` are trace class. Here `Θ_{ρ p}` is
`Character.distribution (μp p) (ρ p)`.

## Results

- `indicator_prod_union_eq` is the elementary identity behind the extension: enlarging `S` to
  `S ∪ E` with local factors `1_{U p}` at the places of `E \ S` does not change the restricted
  tensor product.
- `operatorTrace_compression_of_factorization` takes the factorization for all `S ⊇ Ebad` as
  its hypothesis `hform` and proves, for an arbitrary finite set `S`,

  `tr (R(f) | P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p) · ∏_{p ∈ Ebad \ S} vol(U p) · dim (ρ p)^{U p}`,

  where `vol(U p) = (μp p).real (U p)` and the dimension is
  `Module.finrank ℂ (fixedVectors (ρ p) (U p))`.

## Proof

Apply `hform` to `S ∪ Ebad` with the local functions `f_p` for `p ∈ S` and the indicator
functions `Hecke.TestFunction.subgroupIndicator (U p)` for `p ∉ S`. By
`indicator_prod_union_eq` the restricted tensor product is the same function `f`. The product
over `S ∪ Ebad = S ⊔ (Ebad \ S)` splits, and `Character.distribution_subgroupIndicator`
evaluates the character at the indicator of `U p` as `vol(U p) · dim (ρ p)^{U p}`.
