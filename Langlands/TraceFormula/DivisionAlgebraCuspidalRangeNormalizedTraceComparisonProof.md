# The trace comparison with a cuspidal factor at a division place, with its constant fixed by volumes: proof

The module `Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonProof`
proves `DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement` as
`divisionAlgebraCuspidalRangeNormalizedTraceComparison`, from the simple trace comparison for
tensors `divisionAlgebraCuspidalSimpleTraceComparison` and the regularity of restricted product
tests `divisionAlgebraRestrictedTestRegularity`.

## For chosen charts

`cuspidalRangeNormalizedTraceComparison_of_integralCharts` fixes split charts
`C : DivisionAlgebraAwayCharts A n p₁ p₂` whose exceptional set is contained in `{p₁, p₂}` and
whose levels at the other finite places are the preimages of `GL_n(O_p)`. It obtains from
`exists_productOrbitalScale` the scale `k = κ / c₂ > 0` of the division test in the orbital
comparison, together with the Haar measure decompositions of the norm-one groups and the
comparison of the averages over the positive split centre that define `κ` and `c₂`. The constant
of the statement is the trace multiplier `c = k⁻¹`.

- *The volume identity* is `DivisionAlgebraAwayCharts.haar_box_eq_of_scales` applied to these
  decompositions, as in the proof of `DivisionAlgebraCuspidalProductTraceComparisonStatement`
  (`cuspidalProductTraceComparison_of_integralCharts`).
- *The comparison* follows the proof of `cuspidalRangeProductTraceComparison_of_charts`. The
  split test is a single tensor (`eq_adelicTestTensor_of_factorization`); the division test is an
  adelic test by the regularity statement and `chartedFactors_locallyConstant`. The tensor
  comparison (`simpleTraceComparison_singleTensor`) is applied to `f` and `k · f'`: the
  unipotent integrals vanish at `p₁` by the vanishing constant terms
  (`finiteTest_twoBlock_vanishing`), the support is regular elliptic at `p₂`
  (`isRegularElliptic_of_mem_tsupport_productTest`), the canonical average of `k · f'` vanishes at
  inseparable rational points (`canonicalNormOneAverage_eq_zero_of_inseparable`), the orbital
  integrals agree at corresponding points (the orbital clause of `exists_productOrbitalScale`),
  and the orbital integrals of `f` vanish at regular elliptic rational points without a division
  parameter (`canonicalOrbitalIntegral_eq_zero_of_no_division_parameter`). Linearity
  (`canonicalIntegratedAction_const_mul`, `operatorTrace_smul`) gives
  `tr R'(f') = k⁻¹ · tr R(f)`, and `canonicalIntegratedAction_mem_cuspidal_productTest` gives the
  cuspidal range from the vanishing constant terms at `p₁`. A finite set `S` containing `p₁` and
  `p₂` contains the exceptional set of `C`.

## The statement

`divisionAlgebraCuspidalRangeNormalizedTraceComparison_of_prerequisites` makes `A` a division
ring through the chart `t₁` (`divisionRing_of_divisionChart`), takes charts from
`nonempty_divisionAlgebraAwayCharts`, and applies the theorem above to `C.twoPlace`, whose
exceptional set is `{p₁, p₂}` and whose levels are the integral preimages
(`mem_integralLevels_iff`, `integralLevels_finite`).
