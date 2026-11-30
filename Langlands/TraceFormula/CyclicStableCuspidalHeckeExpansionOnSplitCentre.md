# Hecke-weighted expansions for cusps trivial on the split centre

## The statement

`Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`
is `CyclicStableCuspidalHeckeExpansionStatement` with two changes:

* the number fields `F` and `E` lie in one universe `u`;
* there is one more hypothesis on the upper cusp `T`,
  `CuspidalPairPoles.IsTrivialOnSplitCentre T`. It sits between the
  unitary central character hypothesis and the `σ`-stability hypothesis,
  in the same position as in
  `CyclicStableCuspidalSpectralComparisonOnSplitCentre`.

Everything else is unchanged. The cyclic degree `l` is at least two. The
place `v` has exactly one place `w` above it. The places `v₁ ≠ v₂` are
split, with the cyclic shift action, and the components of the upper
presentation `P` above them are supercuspidal. The component at `w` is
irreducible and admissible.

The conclusion is the conclusion of `CyclicStableCuspidalHeckeExpansionStatement`.
It gives admissibility of the pullback `PiV` of the component at `w` to
`GL_{r+1}(F_v ⊗_F E)`, a σv-intertwiner `A` of `PiV`, and Haar measures
`μF` on `GL_{r+1}(F_v)` and `μE` on `GL_{r+1}(F_v ⊗_F E)`. Together these
satisfy `HasCuspidalHeckeTraceComparison` on the test family
`RegularNormConcordantPair σv l μF μE`, whose members are concordant,
regularly supported pairs with lower determinants in the norm group. The
lower test is the second component of each pair. The selected twisted trace
is the twisted trace of `PiV` against `A` for `μE`. All auxiliary
universes of `HasCuspidalHeckeTraceComparison` are `u`, which is
`max u u`.

The extra hypothesis is what the split-centre reduction
`cyclicStableCuspidalSpectralComparison_of_splitCentre` provides for
free. It twists the upper cusp by a unitary norm power until the cusp is
trivial on the split centre, and it untwists the conclusion afterwards. A
proof of the Hecke-weighted expansions may therefore assume this
normalization.

## The reduction

`CyclicStableCuspidalSpectralComparisonOnSplitCentreHeckeReductionStatement`
states that two premises imply
`CyclicStableCuspidalSpectralComparisonOnSplitCentre.{u, uV, uW}`. The
premises are:

* the cyclic cuspidal fibre theorem `CyclicCuspidalFiberStatement.{u, u, uV, uV}`;
* `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement.{u, uV, uW}`.

`cyclicStableCuspidalSpectralComparisonOnSplitCentre_of_heckeExpansion`
proves it. The proof is the proof of
`cyclicStableCuspidalSpectralComparison_of_heckeExpansion`, with the
split-centre hypothesis passed through to the expansions:

* The cyclic degree is positive.
* **Degree one.** The degree-one comparison
  `cyclicStableCuspidalSpectralComparisonDegreeOne` gives the conclusion
  directly. It does not need the split-centre hypothesis.
* **Degree at least two.** The cyclic algebra condition makes `E/F` a
  cyclic Galois extension. The expansions give `PiV`'s admissibility, the
  intertwiner, the Haar measures and the Hecke comparison.
  `cuspidalHeckeTraceAssembly` turns the Hecke comparison and the fibre
  theorem into a finite family of lower cusps with presentations, their
  admissibility at `v`, and one set of coefficients. Each test pair in
  `CyclicStableLocalComparison` belongs to `RegularNormConcordantPair`, so
  applying the assembled trace identity gives the required equality.

Combined with `cyclicStableCuspidalSpectralComparison_of_splitCentre` and
`cyclicStableCuspidalSpectralComparison_of_sameUniverse`, this reduces
`CyclicStableCuspidalSpectralComparisonStatement` to the fibre theorem and
the expansions for cusps trivial on the split centre.

## Source

This is the spectral step of the comparison in Arthur–Clozel (1989),
Chapter 1, §6.3(b), identity (6.5), printed p. 57. The step goes from the
comparison of trace formulas, (6.2), to the sum of lower local characters,
under the normalization of the central character by a unitary twist.
