# Spherical Hecke characters of subspaces of `L²([G'])` at a split place

Module `Langlands.TraceFormula.DivisionSphericalHeckeBridge`.

## Setting

`E` is a number field, `A` a finite-dimensional `E`-algebra with unit group scheme `G'`
(`FiniteAlgebraUnits.groupScheme`), `p` a finite place of `E` and
`s : E_p ⊗[E] A ≃ M_{r+1}(E_p)` an isomorphism of `E_p`-algebras (a matrix chart at `p`). The
chart `DivisionHeckeClass.localChart p s` sends a point of `G'(E_p) = PlaceGroupPoints E G' p`,
a unit of `E_p ⊗[E] A`, to `GL_{r+1}(E_p) = FiniteLocalGL E (r+1) p`.

Two models of the unramified Hecke algebra at `p` occur in the Library. The Hecke algebra
`Hecke.HeckeAlgebra.Corner μp U'` is defined for any Haar measure `μp` and compact open subgroup
`U'` of `G'(E_p)`. The spherical Hecke algebra
`Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r` is the Hecke algebra of
`GL_{r+1}(E_p)`, with its canonical `p`-adic topology
(`canonicalGeneralLinearTopology` of the `p`-adic field `CompletionPadic.padicField p`), for the subgroup `GL_{r+1}(O_p)`
(`Unramified.sphericalOpenSubgroup`) and the Haar measure giving it mass one
(`Unramified.sphericalHaar`). The predicate
`DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn σ W χ` says that the subspace `W` of the
space of a representation `σ` of `GL_{r+1}(E_p)` contains a nonzero smooth vector fixed by
`GL_{r+1}(O_p)` and that the spherical Hecke algebra acts on all such vectors of `W` by the
character `χ`. This module passes from the first model, for the preimage `U'` of
`GL_{r+1}(O_p)` under the chart, to the second, for the action
`DivisionHeckeClass.divisionL2LocalAction hG' p s` of `GL_{r+1}(E_p)` on the canonical
`L²([G'])`.

## Results

- `RankinSelberg.map_eq_normalizedCompactOpenHaar`: an isomorphism of topological groups
  `Θ : G ≃ₜ* G'` carries a regular Haar measure `μ` of `G` with `μ(K) = 1`, for an open subgroup
  `K`, to `RankinSelberg.normalizedCompactOpenHaar K'`, the Haar measure of `G'` normalized on
  the compact open subgroup `K' = Θ(K)`.
- `continuous_localChart_canonical`, `continuous_localChart_symm_canonical`: the chart
  `localChart p s` and its inverse are continuous for the canonical `p`-adic topology of
  `GL_{r+1}(E_p)`.
- `divisionSphericalChart p s : G'(E_p) ≃ₜ* GL_{r+1}(E_p)`: the chart as an isomorphism of
  topological groups, for the canonical `p`-adic topology on the target
  (`divisionSphericalChart_apply`: its values are those of `localChart p s`).
- `divisionSphericalChart_mem_iff`: if `U'` is the preimage of the integral subgroup
  `GeneralLinearGroup.integralSubgroup` of `GL_{r+1}(E_p)` under `x ↦ s(x)` on units of
  `E_p ⊗[E] A` (hypothesis `hUv`, with the units identified by `finiteAlgebraPlaceUnitEquiv`),
  then `x ∈ U'` if and only if `divisionSphericalChart p s x` lies in the spherical subgroup.
- `measurePreserving_divisionSphericalChart`: for such `U'` and a regular Haar measure `μp` of
  `G'(E_p)` with `μp(U') = 1`, the chart carries `μp` to the spherical Haar measure.
- `divisionSphericalCharacter p s μp hreg U' hU' hUv hvol χ`: the character `χ ∘ e^*` of the
  spherical Hecke algebra, for a character `χ` of the Hecke algebra of `U'`, where `e^*` is the
  pullback of Hecke algebras (`Hecke.HeckeAlgebra.Corner.pullback`) along
  `e = divisionSphericalChart p s`.
- `divisionL2LocalAction_eq_comp_symm`: the action `divisionL2LocalAction hG' p s` is the
  restriction `summandLocalAction hG' p` to `G'(E_p)` of the right regular representation on
  `L²([G'])`, composed with the inverse of `divisionSphericalChart p s`.
- `hasSphericalHeckeCharacterOn_divisionL2LocalAction`: let `W` be a subspace of `L²([G'])`
  containing a nonzero vector of the smooth part of `summandLocalAction hG' p` fixed by `U'`,
  such that the Hecke algebra of `U'` acts on all such vectors of `W` by `χ`. Then
  `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p s) W (χ ∘ e^*)` holds.

## Proofs

For the measure, the image of `μ` under `Θ` is a regular Haar measure of `G'` with mass one on
`K'`, since `Θ⁻¹(K') = K`. Two regular Haar measures are proportional
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular`), and the factor is one because
both give `K'` mass one.

For the topology, the module `Langlands.TraceFormula.DivisionLocalChartTopology` gives the chart
as an isomorphism of topological groups onto `GL_{r+1}(E_p)` with the topology of units of the
matrix algebra, and `FiniteAdelicGL.localGL_topology_eq` identifies that topology with the
canonical `p`-adic one. The subgroups are compared by
`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`: the spherical subgroup is the integral
subgroup. The measure statement is the first result applied to the chart.

The identity of actions holds by unfolding the definitions. The last result is then
`Hecke.cornerCharacterOn_comp_symm` of the module
`Langlands.Representation.Hecke.CornerActionTransport`, applied to the chart, the measures `μp`
and the spherical Haar measure, the subgroups `U'` and `GL_{r+1}(O_p)`, and the representation
`summandLocalAction hG' p`.
