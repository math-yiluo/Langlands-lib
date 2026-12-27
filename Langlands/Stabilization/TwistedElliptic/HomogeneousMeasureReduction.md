# The Tamagawa measure on the adelic homogeneous space from its inputs

`homogeneousMeasureReduction` proves `HomogeneousMeasureReductionStatement`
of `HomogeneousMeasureInputs.lean`. Assuming `TorusResolutionStatement`,
`AdelicCosetStatement`, `AdelicTransportStatement`,
`ConnectedTamagawaStatement`, `OrbitCountabilityStatement` and
`EnlargementIndependenceStatement`, it proves `HomogeneousMeasureStatement`.
That statement is the existence and uniqueness of the measure of Labesse
(2001), §3.3, p. 428, on \(H^0(\mathbb A_F, I\backslash G)\), together with
its regularity and right invariance. This file does not prove any of the six
assumptions.

## Proof

Fix a connected reductive \(G\), an automorphism \(\theta\) and a
quasi-semisimple rational point, and let \(I\) be its stable centralizer.

1. **Existence in every enlargement.** Let \(P\) be a connected enlargement
   of a torus resolution \(R\). `AdelicCosetStatement` gives the comparison
   bijection \(e\). `AdelicTransportStatement` gives closed stabilizers and a
   transported family \(m\) of stabilizer measures.
   `ConnectedTamagawaStatement`, applied to the connected reductive enlarged
   group, gives a connected Tamagawa measure.
   `OrbitCountabilityStatement` gives a countable set of representatives
   whose orbits cover the Galois-fixed classes. Through \(e\) these orbits
   cover all adelic cosets. `AdelicPair.exists_measures` from
   `HomogeneousMeasureCharts.lean` then gives a topology and measure \(dx\)
   with `P.Measures dx`.
2. **Uniqueness in one enlargement.** `AdelicTransportStatement` and
   `ConnectedTamagawaStatement` give uniqueness of the transported family and
   of the connected Tamagawa measure. `AdelicPair.measures_unique` then shows
   that two topologies and measures computed in the same \(P\) are equal.
3. **The measure.** `TorusResolutionStatement` gives a resolution \(R\), and
   `AdelicCosetStatement` an enlargement \(P\) of it. Step 1 gives \(dx\) with
   `P.Measures dx`, so `IsCosetTamagawa dx` holds. If `IsCosetTamagawa dx'`
   holds through \(R'\) and \(P'\), then `EnlargementIndependenceStatement`
   moves `P'.Measures dx'` to `P.Measures dx'`, and step 2 gives
   \(dx' = dx\).
4. **Properties.** Let \(dx'\) be computed in some \(R'\) and \(P'\).
   `AdelicPair.regular_invariant_of_measures`, with the closed stabilizers of
   `AdelicTransportStatement`, gives `CosetMeasure.Regular` and
   `CosetMeasure.Invariant`. `EnlargementIndependenceStatement` shows that
   \(dx'\) is computed in every resolution and connected enlargement.
