# The fibre identity of the comparison of a division algebra with `GL_n`

Module: `Langlands.TraceFormula.TwoPlaceFibreIdentity`.

Setting: as in `Langlands.TraceFormula.TwoPlaceGlobalChoices`. `E` is a number field, `A` a
central simple algebra of dimension `n²` over `E` with unit group scheme `G'`, a division algebra
`Δ_j` at the finite places `p₁ ≠ p₂` and split elsewhere. `s`, `sInf`, `U'`, `c` are data of the
cuspidal trace comparison (`DivisionAlgebraCuspidalProductTraceComparisonStatement`) for the
measures `μ_j = (splitLocalHaar p_j).map (splitLocalChart p_j)` and `μ'_j = ν_j.map (chart_j)`,
with box clause `hbox` and comparison clause `hGT`.

## Statements

* `twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x`: for a finite set `T₀ ∋ p₁, p₂` and a place
  `x ∉ T₀`, the algebra map from the spherical Hecke algebra of `(GL_n(E_x), GL_n(O_x))` to that
  of `(G'(E_x), U' x)` obtained by pulling back along `twoPlaceLocalEquiv`
  (`Hecke.HeckeAlgebra.Corner.pullback`).

* `twoPlaceFibreIdentity`: assume `ArchimedeanUnitaryCharacterSeparationStatement` and
  `ArchimedeanUnitaryTraceClassStatement`. Let `P₂ j` and `P₁ i` be families of closed subspaces of
  `L²([GL_n])` and of `L²([G'])` over which the traces of the integrated operators expand
  (hypotheses `hexp₂`, `hexp₁`), with factorization data `D₂ j`, `D₁ i` (`SummandFactorization`)
  for the subgroups `GL_n(O_v)`, `U' v` and the measures `splitLocalHaar`, `divisionLocalHaar` of
  `TwoPlaceGlobalChoices`; the archimedean measure `μinf₁` of `G'` is the image of the Haar measure
  `μinf₂` of `GL_n(E_∞)` under the archimedean charts. Let `T₀ ∋ p₁, p₂, u` with `u ≠ p₁, p₂`, and
  let `i₀` be a summand of `L²([G'])` whose local components have lines of `U' p`-fixed vectors
  for `p ∉ T₀`. Take test functions at the places of `T₀` as in `cuspidalHeckeTestComparison`:
  matching functions `floc p_j`, `f'_j` at `p₁`, `p₂` (elliptic and regular supported), a test
  with vanishing constant terms at `u`, and the families `fs₂` on `GL_n` and `fs₁` on `G'` formed
  from them. Then

  `∑' i, ∏_{p ∈ T₀} Θ_{(D₁ i).ρ p}(fs₁ p) = ∑' j, ∏_{p ∈ T₀} Θ_{(D₂ j).ρ p}(fs₂ p)`,

  where `i` runs over the summands of `L²([G'])` with lines of fixed vectors off `T₀` whose Hecke
  characters, pulled back by `twoPlacePullback`, and whose archimedean components (transported by
  `divisionInfiniteChart`) agree with those of `i₀`, and `j` runs over the summands of `L²([GL_n])`
  with lines of fixed vectors off `T₀`, the Hecke characters of `i₀` pulled back by
  `twoPlacePullback`, and archimedean component unitarily equivalent to that of `i₀`. The
  characters `Θ` are taken for the measures `divisionLocalHaar p` and `splitLocalHaar p`.

This is the identity of the fibres of the comparison of the trace formulas of `G'` and `GL_n`
over a common family of Hecke characters and archimedean components, as in
P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, §B.1.

## Proof

`cuspidalHeckeTestComparison` (module `CuspidalHeckeTestTraces`) turns the comparison clause into
the identity, for every archimedean test and every family of spherical Hecke tests off `T₀`, of the
sums over the two families of summands of `c_{D₁} · tr σ(f_∞) · ∏_{T₀} Θ · ∏ χ(h)` and
`c · c_{D₂} · tr σ(f_∞) · ∏_{T₀} Θ · ∏ χ(h)`. Here the local groups off `T₀` are identified by
`twoPlaceLocalEquiv` (measure preserving and compatible with the subgroups,
`measurePreserving_twoPlaceLocalEquiv`, `mem_iff_twoPlaceLocalEquiv`), and the archimedean
measures correspond by the hypothesis on `μinf₁`. Then `tsum_heckeArchimedeanFibre_eq` (module
`HeckeTestComparison`) separates the Hecke characters and the archimedean components and gives
the identity of the fibre sums. Its hypotheses are: the volume one of the subgroups off `T₀`
(`divisionLocalHaar_comp_of_ne`, `splitLocalHaar_integral`); the dichotomy `0` or `1` for the
dimension of fixed vectors (`finrank_fixedVectors_divisionCompSubgroup`,
`finrank_fixedVectors_splitIntegralSubgroup`); the constant of every summand of `L²([G'])` being
that of `i₀` (`SummandFactorization.c_eq`); and `c · c_{D₂ j} = c_{D₁ i₀}`
(`constant_mul_eq_of_twoPlaceChoices`).
