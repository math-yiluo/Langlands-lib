# Weighted split principal series at one radius over a number field

This is a specialization of the outside coefficient and change of places in
Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2, to the
diagonal torus of split SL₂. The argument extends the compact picture
calculation of `OutsideSplitWeightedSum` to a number field at a fixed real
radius $t$. It makes no assertion about summability as $t$ varies.

Fix maximal compact subgroups for the ambient group and the torus as in
`finite_sectionVisibleAt`, and a cocharacter basis for the torus frame.
For the norm-one test $f$ and ambient Haar measure $dg$, `sectionVisibleAt`
consists of the classes in `D.support t` whose induced action on $f$ is
nonzero at some real twist. To prove finiteness, lift the test to an
ordinary test. Each entry of its kernel is a torus transform by
`kernel_eq_integral_entryTest`. The torus function lies in the ordinary
Hecke space by `ordinary_torusEntry`. Consequently `main_profiles` and
`finite_visibleOrbits` give finite support for each entry, simultaneously
at every twist. Left and right finiteness let `finite_operator_support`
reduce the whole kernel to finitely many entries. Vanishing passes from
the normalized operator to sections by restriction and Haar scaling.

`RadiusSectionWeights` allows an endomorphism of the actual section space
for each class and quotient parameter. `weightedAtTerm` multiplies the
discrete coefficient, a scalar function on the quotient and the weighted
trace of the test. `weightedAtPairing` sums the integrals over the classes.
All terms outside `sectionVisibleAt` vanish, regardless of the weights.

Assume `ControlledWeight` on the visible classes. For a scalar function
satisfying `AnalyticEstimate` on each orbit, `integrable_weightedTrace`
gives integrability there. The finite support gives summability of the
integrals of norms and permits exchanging sum and integral. For a Levi
space $L$, `weightedAtRadius_absolute` applies this argument to
`radiusWeight` on the quotient axis. For $V\subseteq T$,
`weightedAtChange_absolute` applies it to each `changeWeight` summand.
`weightedAtPairing_split` integrates `outsideAt_split` and exchanges the
finite sums over classes and Levi spaces. All these formulas use the same
section weights on both sides and any additive Haar measure on the quotient.
