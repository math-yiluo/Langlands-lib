# The trace comparison for restricted products with a cuspidal factor, from the tensor comparison

The theorem `divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites` proves

`DivisionAlgebraCuspidalSimpleTraceComparisonStatement →
 DivisionAlgebraRestrictedTestRegularityStatement →
 DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`.

The first hypothesis is the simple trace comparison between `GL_n` and the unit group of a
central division algebra for a finite sum of tensors on the split side, under matching of the
rational orbital terms (Deligne–Kazhdan–Vignéras 1984, §B.1.a). The second is the regularity
of restricted product tests on the unit group. The compactness of the norm-one automorphic
quotient of the unit group is taken from `divisionAlgebraUnitsCompactQuotient`.

## Auxiliary statements

* `isAdelicTestFunction_const_mul`: constant multiples of adelic test functions are adelic
  test functions.
* `canonicalIntegratedAction_congr`, `canonicalIntegratedAction_const_mul`: the canonical
  integrated action depends only on the weight and commutes with multiplication of the weight
  by a constant.
* `simpleTraceComparison_singleTensor`: the tensor comparison for a single tensor
  `a ⊗ b`, with its two orbital hypotheses stated for the Borel σ-algebras of the coset
  spaces and, for the matching hypothesis, for pairs of rational points satisfying
  `Corresponds F A`. The statement of the tensor comparison quantifies over arbitrary Borel
  σ-algebras on the coset spaces; these are equal to the Borel σ-algebra by
  `BorelSpace.measurable_eq`. After identifying these σ-algebras, the proof applies
  the two orbital hypotheses to the supplied measures with their right invariance,
  finiteness on compact sets and positivity on nonempty open sets. Summing over `Fin 1`
  gives the original tensor. Congruence transports the orbital integrals of the canonical
  averages along this equality, and `canonicalIntegratedAction_congr` transports the
  trace class property and the trace.
* `chartedFactors_locallyConstant`: local factors of a division test that are
  Schwartz–Bruhat functions read in the charts (`placeChart` at the two division places,
  `finiteSplitPointEquiv` at the split places of `S`) are locally constant and compactly
  supported.

## The comparison for chosen charts

`cuspidalRangeProductTraceComparison_of_charts` fixes a structure
`C : DivisionAlgebraAwayCharts A n p₁ p₂` and proves the conclusion of the statement for
`S₀ = C.exceptional`, the charts and the levels of `C`, with the constant `c = k⁻¹`, where
`k > 0` is the constant of `exists_productOrbitalScale`. Let `f`, `f'` be the restricted
products of the statement for a finite set `S ⊇ C.exceptional`.

1. `eq_adelicTestTensor_of_factorization` identifies `f` with the tensor of the archimedean
   kernel and `finiteTest F n S floc`; it is an adelic test function by
   `isAdelicTestFunction_adelicTestTensor`. The regularity statement and
   `chartedFactors_locallyConstant` show that `f'` is an adelic test function.
2. The tensor comparison is applied to the single tensor `f` and to the division test
   `k · f'`:
   * the unipotent integrals of the finite test vanish at `p₁` because `floc p₁` has
     vanishing constant terms (`finiteTest_twoBlock_vanishing`);
   * the support of the tensor is regular elliptic at `p₂` because `floc p₂` is elliptic
     supported (`isRegularElliptic_of_mem_tsupport_productTest`);
   * the canonical average of `k · f'` vanishes on the conjugates of rational points with
     inseparable reduced characteristic polynomial, because `f'₂` is supported in the regular
     set (`canonicalNormOneAverage_eq_zero_of_inseparable`);
   * at corresponding rational points the orbital integrals of the canonical averages of `f`
     and `k · f'` agree (`exists_productOrbitalScale`);
   * the orbital integrals of the canonical average of `f` vanish at regular elliptic
     rational points whose characteristic polynomial does not occur in `A`: such a point fails
     to be elliptic at at least one of `p₁`, `p₂`, because a rational polynomial irreducible at
     both division places is the reduced characteristic polynomial of an element of `A`
     (`exists_rational_reducedCharpoly_of_irreducible_at_division_places`, an instance of the
     local criterion for maximal subfields of a division algebra over a number field,
     Platonov–Rapinchuk 1994, §1.5.1, printed p. 38); at such a place the local orbital
     integrals of `floc p_i` vanish off the elliptic set
     (`canonicalOrbitalIntegral_eq_zero_of_no_division_parameter`).
3. The comparison gives integrability, trace class and
   `tr R(k · f') = tr R(f)`. Since `R(k · f') = k · R(f')`, the operator `R(f')` is trace
   class with `tr R(f') = k⁻¹ · tr R(f)`.
4. The image of `R(f)` is cuspidal by `canonicalIntegratedAction_mem_cuspidal_productTest`,
   which uses the vanishing constant terms of `floc p₁`.

## The statement

In `divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites` the algebra `A`
is a division ring because it embeds in the division algebra `Δ₁`
(`divisionRing_of_divisionChart`), and `nonempty_divisionAlgebraAwayCharts` provides the
charts `C` from the hypotheses that `A` splits at the finite places other than `p₁`, `p₂`
and at infinity. The data `S₀`, `s`, `sInf`, `U'` of the statement are
`C.exceptional`, `C.finite`, `C.infinite`, `C.levels`.
