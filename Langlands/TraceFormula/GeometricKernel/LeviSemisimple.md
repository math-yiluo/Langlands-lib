# Quasi-semisimple parts along the unipotent radical, from the standard Levi

Module `Langlands.TraceFormula.GeometricKernel.LeviSemisimple`.

Let `G` be a connected reductive group over a number field `F` and `θ : G ≅ G` an automorphism
with a based action `b` (module `Langlands.TraceFormula.TwistedParabolic.Based`). Fix an index
`I`, a set of orbits of the permutation `b.perm` of the simple relative roots. Let
`J = roots b.perm I` be the union of these orbits, a `b.perm`-stable set of simple roots. The standard parabolic `P_J = M_J N_J` then has
Levi subgroup `M_J` and unipotent radical `N_J`. The quasi-semisimple part `IsSemisimplePart θ d s` is defined in
`Langlands.TraceFormula.GeometricKernel.Classes` (`d = u * s = s * θ(u)` with `u` unipotent and
`s` twisted semisimple). This module proves the Levi case of the radical statement
`RadicalSemisimpleConjugacyStatement` (module `RadicalSemisimple`). The point `d` is taken in
`M_J(F)` instead of `P_J(F)`. `leviSemisimpleConjugacy_of_unique` works over a number field in any universe and
assumes existence and uniqueness of the quasi-semisimple part for every rational point
of this group and twist. `leviSemisimpleConjugacy` supplies this hypothesis from the
first assertion of `JordanStatement`.

The argument replaces the usual Lie algebra argument (semisimplicity of `Ad(s) ∘ θ` on the Lie
algebra of `N_J`) by fixed-point properties that follow from that uniqueness, together with an
induction along a central series of `N_J(F)` with finite-dimensional rational layers.

## Declarations

- `map_innerIso_hom`: on rational points, the inner automorphism `G.innerIso c` acts by
  `p ↦ c * p * c⁻¹`.
- `semisimplePart_mem_centralizer`: let `χ` be a cocharacter whose values `θ` moves only by
  central factors (the hypothesis `hχ`), and assume uniqueness of quasi-semisimple parts. Then the
  quasi-semisimple part `s` of a rational point `m` of the centralizer `Z_G(χ)` lies in
  `Z_G(χ)`. For a rational `t`, the inner automorphism by `χ(t)` commutes with `θ`
  (`innerIso_comp_hom_comm`) and fixes `m`. So `χ(t) s χ(t)⁻¹` is again a quasi-semisimple part
  of `m` (`IsSemisimplePart.map_of_comm`), and uniqueness gives `χ(t) s = s χ(t)`. The field is
  infinite, so `s` lies in `Z_G(χ)` by `mem_dynamicCentralizer_of_forall_commute`.
- `fixed_of_twistedDefect_fixed`: the fixed-point property. Let `u * s = s * θ(u)` with `s`
  twisted semisimple, `u` unipotent and in `Z_G(χ)`, and put `β(y) = s * θ(y) * s⁻¹`. Let `x` be a
  rational point such that `e = (u⁻¹ x u)⁻¹ β(x)` lies in the unipotent subgroup `U_G(χ)` and is
  `β`-fixed. Then `β(x) = x`. Indeed `x⁻¹ (u s) θ(x) = (u e) s`. Also `s θ(u e) = (u e) s`, because
  `β(u) = u` and `β(e) = e`. The point `u e` is unipotent by
  `isUnipotentSection_mul_of_mem_unipotent`, so `s` is a quasi-semisimple part of
  `x⁻¹ (u s) θ(x)`. So is `x⁻¹ s θ(x)` (`IsSemisimplePart.twistedConj`). Uniqueness gives
  `s = x⁻¹ s θ(x)`, which is `β(x) = x`.
- `leviSemisimpleConjugacy`: assuming `JordanStatement`, for `m ∈ M_J(F)` and `n ∈ N_J(F)`, if
  `s` is the quasi-semisimple part of `m` and `t` that of `m * n`, then
  `t = r⁻¹ * s * θ(r)` for some `r ∈ N_J(F)`.

## Proof of `leviSemisimpleConjugacy`

1. `BasedAction.exists_dynamic_of_index` (module
   `Langlands.TraceFormula.TwistedParabolic.StableCocharacter`) gives a cocharacter `χ` with
   `M_J = Z_G(χ)` and `N_J = U_G(χ)`, whose values `θ` moves only by central factors. The
   group `N_J(F)` is step `0` of the rational filtration `rationalFiltration G χ`
   (`rationalFiltration_zero`).
2. Write `m = u * s = s * θ(u)`. By `semisimplePart_mem_centralizer`, `s ∈ M_J(F)`, hence also
   `u = m s⁻¹ ∈ M_J(F)`.
3. On `H = N_J(F)` consider the endomorphisms `β(y) = s θ(y) s⁻¹` and `α(y) = u⁻¹ y u`. Both
   preserve every step of the rational filtration: `θ` does by `comp_mem_rationalFiltration`
   (using `isEquivariant_conjugation`), and conjugation by points of `M_J(F)` does by
   `conj_mem_rationalFiltration`. They commute, because `s θ(u) s⁻¹ = u`.
4. `exists_centralSeriesCoordinates` (module
   `Langlands.GroupScheme.Dynamic.RationalFiltrationSeries`) makes the filtration a
   `CentralSeriesCoordinates` structure whose layers are finite coordinate spaces over `F`. These layers are
   finite-dimensional over `ℚ`, since `F` is a number field. The two hypotheses of
   `CentralSeriesCoordinates.twistFixable` (module `Langlands.GroupTheory.TwistedFixedFiltration`)
   are the fixed-point property `fixed_of_twistedDefect_fixed`, applied with `u` and with `1`.
   Hence `twistFixable` at step `0` holds.
5. Apply it to `y = s n s⁻¹`. This gives `ν ∈ N_J(F)` such that `w = α(ν)⁻¹ y β(ν)` is
   `β`-fixed. Then `ν⁻¹ (m n) θ(ν) = (u w) s` and `s θ(u w) = (u w) s`. Also `u w` is unipotent
   (`isUnipotentSection_mul_of_mem_unipotent`), so `s` is the quasi-semisimple part of
   `ν⁻¹ (m n) θ(ν)`. Twisted conjugation by `ν⁻¹` (`IsSemisimplePart.twistedConj`) shows that
   `ν s θ(ν)⁻¹` is a quasi-semisimple part of `m n`. Uniqueness gives `t = r⁻¹ s θ(r)` with
   `r = ν⁻¹`.
