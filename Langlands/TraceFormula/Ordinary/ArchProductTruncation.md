# Truncation of two-factor archimedean Schwartz tests

The module `Langlands.TraceFormula.Ordinary.ArchProductTruncation` proves that every
test of the product Schwartz space `archSchwartzProduct R T Z ζ Y η π d ρ k` on `G × H`
is a limit, in the topology of all mixed derivative seminorms, of tests with compact
support modulo `Z × Y` (`ArchProduct.mem_closure_supported`). It is the two-factor
analogue of `Arch.exists_truncation` in `Langlands.TraceFormula.Ordinary.ArchTruncation`,
and it is the first of the two approximation steps behind the density of two-factor
Hecke tests in `archSchwartzProduct` (the statement `ArchProductDensityStatement` of
`Langlands.TraceFormula.Ordinary.ArchProductHecke`). This file does not treat the
second step (approximation of a compactly supported test by tests of finite type).

All declarations live in the namespace `Langlands.TraceFormula.Ordinary.ArchProduct`.

## Mathematical content

Let `π : G → Q` be a continuous, open, surjective homomorphism with kernel `Z` onto the
group `Q` of a real reductive group `S`, and let `ρ : H → P` with kernel `Y` be the same
for `U`. The seminorms of `archSchwartzProduct` are

  `bound((p, r), (q, s)) f = sup_x |D_{p,q} f (x)| · Ξ(π x₁)⁻¹ (1 + σ(π x₁))^r ·
     Ξ'(ρ x₂)⁻¹ (1 + σ'(ρ x₂))^s`,

where `D_{p,q}` differentiates along the words `p` in the first variable and `q` in the
second, `Ξ, Ξ'` are Harish-Chandra spherical functions and `σ, σ'` the Cartan lengths.
`Arch.Cutoff.exists_error` supplies, for each factor, smooth `Z`-invariant functions
`eₙ` on `G` such that `1 - eₙ` has compact support modulo `Z` and `eₙ = 0` where
`σ(π g) ≤ n`. They form an error family (`Arch.Cutoff.IsError`: `eₙ = F ∘ scaledₙ ∘ π`
for one smooth profile `F`), so they are bounded uniformly in `n`
(`IsError.bounded`), and their left and right invariant derivatives are again error
families (`IsError.left`, `IsError.right`). Write `f ↦ eₙ(x₁) f(x)` for the cut in the first
variable and `f ↦ eₙ'(x₂) f(x)` for the cut in the second. The proof shows that every
seminorm of `eₙ(x₁) f` tends to zero, then that of `eₙ'(x₂) f`, and composes the two
truncations `(1 - eₙ(x₁)) f` and `(1 - eₘ'(x₂)) (1 - eₙ(x₁)) f`.

The estimate for the first variable is the single-factor one of
`Langlands.TraceFormula.Ordinary.ArchTruncation`, carried out with the second-variable
derivatives applied first. Derivatives in the second variable commute with multiplication
by a function of the first variable (`inner_scale`), so
`D_{p,q}(eₙ(x₁) f) = D_{p,0}(eₙ(x₁) · D_{0,q} f)`. The derivatives in the first variable
are expanded by the Leibniz rule (`first_scale_left`, `first_scale_right`): every term
but the one without derivatives on `eₙ` carries a derivative of the error family,
which is again an error family (`IsError.left`, `IsError.right`), so induction on the
words reduces to the term `eₙ(x₁) · g`. There `eₙ` vanishes where `σ(π x₁) ≤ n`, and
elsewhere `1 ≤ (1 + σ(π x₁)) / (1 + n)`, so the supremum is at most `M / (1 + n)` times
the seminorm of `g` with exponent `r + 1` in the first variable, which is finite.

For the second variable, the same estimate is applied with the roles of the factors
exchanged by `swap`, to the function `D_{p,0}` read through the swap and with the
first-variable weight carried as an extra weight; no commutation of derivatives of the
two variables beyond `inner_scale` is used.

## Contents

- `scale R T e f` is the smooth function `x ↦ e(x₁) f(x)` for `e` smooth on `G` and `f`
  smooth on `G × H`; `scaleSecond R T e f` is `x ↦ e(x₂) f(x)` for `e` smooth on `H`,
  defined as `swap T R (scale T R e (swap R T f))`.
- `slice_scale`, `slice_first`, `first_nil`, `first_append_left`, `first_append_right`:
  how the first-variable derivative `first R T p` interacts with slices and with
  appending a letter to the words.
- `first_scale_left`, `first_scale_right`: the Leibniz rule for one left or right
  invariant derivative of `scale R T e f` in the first variable.
- `inner R T q f`, the derivative along `q` in the second variable written on `G × H`,
  with `mixed_eq : mixed R T p q f = first R T p (inner R T q f)` and `inner_scale`.
- `cutBound R T π d Φ κ V r f`: the weighted supremum
  `sup_o |Φ f (o)| · Ξ(π (κ o))⁻¹ (1 + σ(π (κ o)))^r · V(o)` for an additive map `Φ`
  from smooth functions on `G × H` to functions on a type `Ω`, a map `κ : Ω → G` and a
  weight `V`. `tendsto_cutBound`: if `Φ (scale R T e f) o = e(κ o) Φ f (o)`, and the
  bound with exponent `r + 1` of every first-variable derivative of `k` is finite, then
  for an error family `eₙ` every bound of `first R T p (scale R T (eₙ) k)` is finite and
  tends to zero.
- `tendsto_bound_scale`, `tendsto_bound_scaleSecond`: for `f` with all product
  seminorms finite, every product seminorm `bound i (scale R T (eₙ) f)`, respectively
  `bound i (scaleSecond R T (eₙ) f)`, is finite and tends to zero. They are
  `tendsto_cutBound` with `Φ` the inclusion and `κ = Prod.fst`, respectively `Φ` the
  first-variable derivative read through `swap` and `κ = Prod.snd`.
- `exists_tendsto_first`, `exists_tendsto_second`: for a test `F` of
  `archSchwartzProduct` and a `Z`-invariant (respectively `Y`-invariant) error family,
  there are tests `uₙ` with `uₙ(x) = (1 - eₙ(x₁)) F(x)` (respectively
  `(1 - eₙ(x₂)) F(x)`) converging to `F`. The function `eₙ(x₁) F(x)` lies in the
  product Schwartz space because it is equivariant (`eₙ` is `Z`-invariant) and has
  finite seminorms by the previous item; then `F - uₙ` is that function, and convergence
  is checked seminorm by seminorm through `withSeminorms`.
- `mem_closure_supported`: every test of `archSchwartzProduct` lies in the closure of
  the tests `f` with `f ∈ supported Z Y C` for some compact `C ⊆ (G ⧸ Z) × (H ⧸ Y)`. The
  set `C` for `(1 - eₘ'(x₂)) (1 - eₙ(x₁)) F` is the product of the compact sets modulo
  `Z` and modulo `Y` outside which `1 - eₙ` and `1 - eₘ'` vanish.

## Implementation notes

The decay estimates use the private helpers `Decays`, `Decays.finite`, `Decays.limit`
and `weight_shift` of `Langlands.Representation.RealReductive.SchwartzCompactApproximation`
through `open private`; they are the same helpers used by
`Langlands.TraceFormula.Ordinary.ArchTruncation`.
