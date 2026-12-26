# Proof of separation from untwisted trace estimates

`traceCriterion` proves `TraceCriterionStatement`, the sufficient condition for the height-zero identity of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, at a single label.

## Inputs fixed before the label

For a proper family `R`, `fullSeparation` supplies the existence of a height slice, the `ProperInputs`, and finite enumerations of the index type and of the regular classes of each Levi. The proof uses only these. The fixed-radius expansion that `fullSeparation` also asserts is not used. The private theorem `sliceInputs` collects the eleven results bundled in `SliceInputs` (`inducedSlice`, `canonicalSliceTransfer`, `sliceSeparation`, `sliceTraceClass`, `traceNormBounds`, `restrictedSlice`, `characterTranslate`, `levelSelectedTranslateEstimate`, `properRemainderIdentification`, `properCoefficient` and `standardAtZero`).

Assume `CanonicalDiscreteTraceClass` and `HasHilbertSchmidtTests` on every untwisted induced source.

* `nonempty_countedSpectrum_iff_canonicalTraceClass` turns the first hypothesis into a `CountedDiscreteSpectrum` for the canonical action.
* `exists_compact_adaptedFrame` gives a compact subgroup and an adapted frame. On each induced source the right action is isometric with continuous orbits, and by `inducedCentre` the canonical central subgroup acts trivially. So `HasHilbertSchmidtTests.countedSpectrum` gives a counted spectrum for that source with this frame.
* `characterSpectrum` transfers both counts to the actions twisted by the normalizing character $\xi$. These are the datum's action `B.action` and the induced actions `P.ρP l`.

## The singleton label

Fix a slice $S$, adelic levels $L$, a finite set $V$, a label $s$ and restricted tensors $f_t$. The estimates are indexed by the singleton $\{s\}$, whose labels are trivially distinct (`DistinctLabels`).

* `AdelicLevels.isRestrictedLevel` gives the level hypothesis `IsRestrictedLevel`.
* `restrictedSlice` shows that each $f_t$ is an adelic test function.
* Since the twist is geometric, it preserves the canonical central subgroup. By `Datum.theta_lift` it then fixes every lifted height `B.lift x`, so $\xi$ is trivial there (`Datum.fixed`). Hence `inducedSlice` shows that each `B.lift x` acts trivially in every normalized induced action `P.ρP l`.

From the two transferred counts, `CountedDiscreteSpectrum.rows` gives the elliptic rows at every compact open finite level. This is `HasEllipticSelection` for the singleton. For each test, `trace_estimates_of_countedSpectrum` gives the two `TraceNormEstimate` hypotheses of `ProperSliceSeparationStatement`.

## Assembly

`properSliceSeparation` gives the label identity for $\xi = 1$, the realized transports and standard intertwiners, the integrability of $f_t$ and of its restriction to the slice, and `IntegrableTraces`. For every realizing pair $(T, W)$ it also gives the separation `DiscreteTermSeparation` with remainder $\int_p$ `mwSum`.

For each test $f_t$, `properFibre` uses `HasEllipticSelection` to prove that every `fibreOp` is trace class. For any realizing transfer $T$ and standard return maps $W$, it proves that `mwSum` is integrable. Applying `leviWeylCount` to its last conclusion identifies the integral with `orbitSum`. This sum weights each fibre trace by the product of the Levi orbit size and `arthurWeight`. Neither $T$ nor $W$ occurs in this expression, so all admissible choices give the same integral.

Finally, take the transfer and intertwining operators of `P` in both identities. The separation identity gives trace class of the canonical compression selected at `canonicalLabel` and expresses the coefficient at height zero as its trace plus the integral. Substituting the orbit sum for that integral leaves the compression unchanged and gives the last clause of `SeparatesAtEveryLabel`.
