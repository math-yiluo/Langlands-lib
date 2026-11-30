# Premises of the spherical trace comparison assembly

Module `Langlands.TraceFormula.CyclicScalarAssemblyPremises`, namespace
`Langlands.TraceFormula`.

The context is that of `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonAssembly`:

* the factored cyclic spectra `C` of number fields `L/K` in one universe;
* a matched archimedean convolution `A`, integrability proofs, compactness proofs of the
  integral subgroups, and local Haar data `H`;
* a finite set `s` of finite places with a place `v` of `s`, and test pairs `F p` at the places
  `p` of `s` other than `v`;
* a place `q` of `L` that is the only place above `v`.

The module proves four of the premises of `CyclicScalarSphericalTraceComparisonAssemblyStatement`
from data that the factored comparison and the split auxiliary tests provide.

## Results

* `cyclicFiniteHaarNormalization_of_normalized` gives the volume normalization.
  * Hypothesis: the measures of `H` at every finite place are `finiteIntegralHaar` and
    `finiteWeilProductHaar`.
  * Conclusion: `CyclicFiniteHaarNormalization K L r H`.
  * Proof: `finiteIntegralHaar_self` and `finiteWeilProductHaar_self`.
* `cyclicScalarAssembly_insert` gives the insertion premise.
  * Hypotheses:
    * `H` is normalized at `v`;
    * among the pairs `F` there is a cusp-form pair at a place `v₁ ≠ v` (vanishing constant
      terms on both sides) and an elliptic pair at a place `v₂ ≠ v`.
  * Conclusion: every concordant regularly supported pair `x` at `v` with norm determinants
    is the local pair at `v` of matched finite tests at `s` whose local pairs at the other
    places of `s` are the `F p`.
  * Proof: `uniquePlaceCyclicFiniteTestPair` turns `x` into a `CyclicFiniteTestPair` at `v`
    with the same lower and grouped upper tests. `exists_matchedFiniteTests_insert_split`
    inserts it.
* `CyclicScalarUpperUnitSupportStatement`, proved by `mem_cyclicScalarUpperUnitSupport`,
  gives membership in the upper unit support.
  * Statement: a fixed upper summand `Q` whose twist factors have exceptional set contained
    in `s` belongs to `cyclicScalarUpperUnitSupport` at `s`.
  * Proof: take a place `p` outside `s`, so outside the exceptional sets of the twist and
    trace factors (`exceptional_mono`). There:
    * the integral subgroup has mass one and its fixed vectors form a line
      (`unitFixedLine`);
    * the twisting operator fixes them (`unitNormalized`).
    So `twistedDistribution_characteristic_of_fixes` gives unit twisted trace `1`.
* `cyclicScalarUpperAwayWeight_ne_zero` gives nonvanishing of the coefficient at `v`.
  * Hypotheses:
    * the exceptional set of the twist factors of `Q` is contained in `s`;
    * the archimedean twisted trace of `Q` is nonzero;
    * the local twisted traces of `Q` at the places of `s` other than `v`, on the grouped
      upper tests of the `F p`, are nonzero.
  * Conclusion: `cyclicScalarUpperAwayWeight` of `Q` is nonzero.
  * Proof: the scale is nonzero (`scale_ne_zero`), `s ∪ exceptional = s`, and the away test
    at a place of `s` other than `v` is the grouped upper test of `F`.

## Use

These four results are premises 1 (volume), 3, 7 (membership of the stable summand in the
unit support) and 9 of the assembly. The split auxiliary tests
`cyclicScalarSplitAuxiliaryTests` give the pairs `F` with the cusp-form and elliptic
properties and the local nonvanishing. The archimedean nonvanishing comes from
`exists_cyclicScalarUpperArchimedeanTraceDetection`.
