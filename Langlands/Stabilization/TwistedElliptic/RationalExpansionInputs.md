# Inputs of the rational expansion of the elliptic trace

The module `Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs` formulates
three sufficient conditions for the well-definedness of the expansion in Labesse's
Proposition V.1.2. It proves that these three, together with
four measure statements already in the Library, imply
`Langlands.Stabilization.TwistedElliptic.RationalExpansionStatement` (module
`Langlands.Stabilization.TwistedElliptic.RationalExpansion`). This file states the three
results and does not prove them.

The expansion comes from J.-P. Labesse, *Stable twisted trace formula: elliptic terms*,
J. Inst. Math. Jussieu 3 (2004), 473–530, §V.1, pp. 520–524. The conventions for Tamagawa measures of
quasi-connected groups are those of J.-P. Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes* (2001), §1.2.

The notation follows the module `RationalExpansion`.
- `G` is a connected reductive group over a number field `F`, and `θ` is an automorphism of `G`.
- `A_L` is `positiveTwistedCentre θ`.
- `f⁰ = fixedAverage M.dz f` is the average of `f` over `A_L`.
- `adelicEndpoint θ p x = x⁻¹ p θ(x)`.
- `EllipticMeasures hG θ` bundles the measures of V.1.2 with their normalizations.

## Statements

### `OrbitalConvergenceStatement`

Suppose `θ` is quasi-semisimple at the origin (`IsQuasiSemisimple θ 1`) and `SplitRegular θ`
holds. Take any `M : EllipticMeasures hG θ`, any continuous character `ω` of `G(𝔸_F)`
trivial on `G(F)`, and any test function `f` (`IsTest hG f`). The statement has two parts.
- For every `y ∈ G(𝔸_F)`, the function `z ↦ f(z y)` is integrable on `A_L` for `M.dz`. This
  is the integral that defines `f⁰`.
- For every elliptic point `p`, `M.OrbitalConverges p ω f⁰` holds. When `ω` is trivial on
  the adelic points of the stable centralizer `I_p`, the integrand of the orbital integral
  descends to `x ↦ ω(x) f⁰(x⁻¹ p θ(x))` on the cosets `I_p(𝔸_F) x`. It is integrable for
  the quotient measure `M.dq p`.

These conditions concern the orbital integrals `O_{δ,ω}(f⁰)` of V.1, p. 523.
Labesse (pp. 521–524) also assumes that `ω` is trivial on `A_G`. He defines
`T_e(f, ω)` by integrating the diagonal elliptic kernel and identifies that integral
with the rational sum in Proposition V.1.2. Here `ellipticTrace` is defined by the
sum itself, with only triviality on `G(F)` required of `ω`. The comparison with
the kernel integral lies outside the reduction below.

### `EllipticFinitenessStatement`

Make the same two assumptions on `θ`, and let `Γ` be a set of representatives of the
elliptic rational twisted conjugacy classes (`IsGamma hG θ Γ`). For every compact
`Ω ⊆ G(𝔸_F)`, only finitely many `p ∈ Γ` admit `z ∈ A_L` and `x ∈ G(𝔸_F)` with
`z · x⁻¹ p θ(x) ∈ Ω`.

This condition strengthens the summability required for the sum in V.1.2. The
orbital integral of `f⁰` at `p` vanishes unless the twisted orbit of `p` meets
`A_L · supp f`.

### `ConjugationInvarianceStatement`

Let `p` and `q` be elliptic points that are conjugate under rational twisted conjugation
(`(rationalTwist θ).IsConjugate ⊤ p q`). The following equalities are required for any
`M : EllipticMeasures hG θ`.
- `M.tau p = M.tau q` expresses equality of the Tamagawa covolumes of the stable centralizers.
- `iota hG θ p = iota hG θ q` expresses equality of Labesse's indices `ι_G`.
- `M.orbital p ω f = M.orbital q ω f` for every character `ω` trivial on `G(F)` and every
  function `f`.

These are the facts that make the terms of V.1.2 depend only on the rational class of `δ`.
Mathematically, conjugation by a rational element is an `F`-isomorphism of the stable
centralizers. It preserves their Tamagawa measures and rational indices, and it carries
one quotient measure to the other.

## The reduction

`RationalExpansion.Inputs` is the conjunction of seven statements. The four measure
statements are `ConnectedTamagawaStatement`, `SplitMeasureStatement`,
`QuasiTamagawaStatement` and `OrbitMeasureStatement`. The other three are the statements
above. The theorem `RationalExpansion.of_inputs : Inputs → RationalExpansionStatement`
establishes well-definedness of the rational sum on the right of V.1.2 as follows.

1. **Existence of the measures** (`measures_nonempty`). Each measure comes from the
   existence half of a statement.
   - `ConnectedTamagawaStatement` supplies the connected Tamagawa measure `dg`.
   - `SplitMeasureStatement` supplies a Haar measure `dz` on `A_L` with the normalization
     `IsTwistedHaar`.
   - `QuasiTamagawaStatement` supplies the quasi-connected Tamagawa measure `di p` and its
     covolume at each elliptic point.
   - `OrbitMeasureStatement` supplies the quotient measure `dq p` on `I_p(𝔸_F)\G(𝔸_F)`
     given by the Weil formula. Its Haar hypotheses come from `IsCovolume`.
2. **Representatives** (`exists_isGamma`). Rational twisted conjugacy is an equivalence
   relation (`isConjugate_refl`, `isConjugate_symm`, `isConjugate_trans`). Choosing one
   point in each class of elliptic points gives a set `Γ` with `IsGamma hG θ Γ`.
3. **Convergence.** The integrability on `A_L` and `OrbitalConverges` are
   `OrbitalConvergenceStatement`.
4. **Summability** (`summable_term`). Take `Ω` to be the topological support of `f`, which is
   compact. If no `z · x⁻¹ p θ(x)` lies in `Ω`, then `f⁰` vanishes on the orbit of `p`, so the
   orbital integral and the term at `p` are zero (`orbital_eq_zero`). By
   `EllipticFinitenessStatement` the terms therefore have finite support, so the family is
   summable.
5. **Independence** (`of_inputs`).
   - For two families of measures `M` and `N`, the uniqueness halves of the four measure
     statements give `M.dg = N.dg`, `M.dz = N.dz`, `M.di p = N.di p` and `M.dq p = N.dq p`
     at every elliptic point `p` (`dg_eq`, `dz_eq`, `di_eq`, `dq_eq`). The measure on `A_L`
     is unique once an elliptic point exists, and the point `p` itself supplies one.
   - So `M.term ω f p = N.term ω f p` (`term_eq`). The covolume `M.tau p` is recovered from
     `IsCovolume` by `EllipticMeasures.tau_eq`.
   - For two sets of representatives `Γ` and `Δ`, sending `p ∈ Γ` to the unique point of
     `Δ` conjugate to it is a bijection (`transfer`, `transfer_bijective`).
   - `ConjugationInvarianceStatement` shows that the terms agree along this bijection
     (`term_conj`). Reindexing the sum by `Equiv.tsum_eq` then gives
     `M.ellipticTrace Γ ω f = N.ellipticTrace Δ ω f`.
