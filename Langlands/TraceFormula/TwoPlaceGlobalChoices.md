# Choices of subgroups and Haar measures for the comparison of a division algebra with `GL_n`

Module: `Langlands.TraceFormula.TwoPlaceGlobalChoices`.

Throughout, `E` is a number field, `A` a central simple algebra of dimension `n²` over `E`,
`G'` the unit group scheme of `A` (`FiniteAlgebraUnits.groupScheme`) and `GL_n` the general
linear group scheme over `E`. The algebra `A` is a division algebra `Δ₁`, `Δ₂` at two finite
places `p₁ ≠ p₂` (through algebra isomorphisms `t_j : E_{p_j} ⊗ A ≃ Δ_j`) and split at every
other finite place, through matrix charts `s p : E_p ⊗ A ≃ M_n(E_p)`. The module fixes the local
data at which the cuspidal trace comparison
(`DivisionAlgebraCuspidalProductTraceComparisonStatement`) and the trace factorizations of the
summands of `L²([G'])` and `L²([GL_n])` (`SummandFactorization`) are compared.

## Topology of the local groups

* `splitPlace_topology E n v`: the local points `GL_n(E_v)` of the group scheme at a finite place
  are Hausdorff, locally compact and totally disconnected. Proof: transport the corresponding
  facts for the matrix group `GL_n(E_v)` of the local field `E_v`
  (`LocalFieldTopology.generalLinear_*`) along the homeomorphism `localGLHomeomorph`.
* `divisionPlace_topology_of_matrix E n A v s` and `divisionPlace_topology_of_division E A v Δ t`:
  the same for the local points `G'(E_v)`, at a split place (through
  `divisionSplitLocalEquiv E A n v s : G'(E_v) ≃ GL_n(E_v)`) and at a place where `E_v ⊗ A` is a
  division algebra `Δ` with its module topology (through `finiteAlgebraLocalChartContinuousEquiv`
  and the topology of `Δˣ`, `JacquetLanglands.units_*`).
* `divisionPlace_topology E A n Δ₁ t₁ Δ₂ t₂ s v`: the three properties hold at every finite
  place `v`, by cases `v = p₂`, `v = p₁`, or neither.

## Subgroups and measures

* `splitIntegralSubgroup E n v`: the compact open subgroup `GL_n(O_v)` (`glIntegralSubgroup`) as
  an open subgroup; `isCompact_splitIntegralSubgroup`; `splitLocalChart E n v`, the identification
  `localGLHomeomorph` of the local points with the matrix group; `splitLocalHaar E n v`, the Haar
  measure giving `GL_n(O_v)` volume one (`RankinSelberg.normalizedCompactOpenHaar`), with
  `splitLocalHaar_integral`; `eventually_mem_splitIntegralSubgroup` and
  `isUniformlyIntegral_splitIntegralSubgroup`, the adelic properties of the family `GL_n(O_v)`.
* `divisionCompSubgroup E A U' hU' v`: the compact open subgroups `U' v` of the comparison, as
  open subgroups.
* `divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂`: the family of Haar measures on the groups `G'(E_v)`
  equal to the given measures `ν₁`, `ν₂` at `p₁`, `p₂` and giving `U' v` volume one at every other
  place. The lemmas `divisionLocalHaar_left`, `divisionLocalHaar_right`, `divisionLocalHaar_of_ne`
  evaluate it; `isHaarMeasure_divisionLocalHaar` (for Haar measures `ν₁`, `ν₂`),
  `regular_divisionLocalHaar_of_ne` and `divisionLocalHaar_comp_of_ne` (volume one of `U' v` off
  `p₁`, `p₂`) record its properties.

## Comparison of the local groups off `p₁`, `p₂`

Assume the shape of the subgroups `U' p` given by the trace comparison: off `p₁`, `p₂`, `U' p` is
the preimage of `GL_n(O_p)` under the chart `s p` (hypothesis `hU's`).

* `mem_divisionCompSubgroup_iff`: off `p₁`, `p₂`, `divisionSplitLocalEquiv` carries `U' p` onto
  `GL_n(O_p)` (from `divisionSplitLocalEquiv_mem_glIntegralSubgroup_iff`).
* `measurePreserving_divisionSplitLocalEquiv`: it carries the measure `divisionLocalHaar p` to
  `splitLocalHaar p`, since both are the normalized Haar measures of corresponding compact open
  subgroups (`RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map`).
* `finrank_fixedVectors_divisionCompSubgroup` and `finrank_fixedVectors_splitIntegralSubgroup`: the
  space of `U' p`-fixed, resp. `GL_n(O_p)`-fixed, vectors of an irreducible admissible
  representation has dimension `0` or `1` (commutativity of the spherical Hecke algebra,
  `finrank_fixedVectors_split_integral`, `finrank_fixedVectors_glIntegralSubgroup`).
* `ne_left_of_notMem`, `twoPlaceLocalEquiv n s hp₁ hp₂ x` (the identification
  `G'(E_x) ≃ GL_n(E_x)` at the places `x` off a finite set `T₀ ∋ p₁, p₂`),
  `measurePreserving_twoPlaceLocalEquiv` and `mem_iff_twoPlaceLocalEquiv`: the same facts indexed
  by the places off `T₀`, in the form used by the Hecke-test comparison.

## The constant of the comparison

`constant_mul_eq_of_twoPlaceChoices`: take the trace comparison with the measures
`μ_j = (splitLocalHaar p_j).map (splitLocalChart p_j)` on `GL_n(E_{p_j})` and
`μ'_j = ν_j.map (chart_j)` on `Δ_jˣ`, and let the archimedean Haar measure of `G'` be the image of
that of `GL_n` under the archimedean charts (`divisionInfiniteChart`,
`GeneralLinearGroupPoints.infiniteHomeomorph`). Then for every summand `P₁` of `L²([G'])` and `P₂`
of `L²([GL_n])` with factorization data `D₁`, `D₂` for these measures, the constant `c` of the
comparison satisfies `c · D₂.c = D₁.c`.

Proof: apply `constant_mul_eq_of_cuspidalComparison` (module `ComparisonConstant`) to boxes made
of a compact set `W` with nonempty interior at infinity, the subgroups `GL_n(O_{p_j})` and
`U' p_j` read through the charts at `p₁`, `p₂`, and the subgroups `GL_n(O_p)`, `U' p` elsewhere.
Their measures are finite and nonzero, and the measures of corresponding local factors off
`p₁`, `p₂` agree by `measurePreserving_divisionSplitLocalEquiv`.
