# Orbit charts on the adelic homogeneous space

`HomogeneousMeasure.lean` defines the measure of Labesse (2001), §3.3,
p. 428, on the adelic cosets \(H^0(\mathbb A_F, I\backslash G)\) through a
connected enlargement \(A\subset H\) (`AdelicPair.Measures`). This module
uses the comparison of cosets, a countable cover, closed stabilizers and
the normalized group measures described below. It constructs the topology
and measure, proves uniqueness within one enlargement under uniqueness
of the group measures, and derives the regularity and invariance that
`HomogeneousMeasureStatement` requires. The gluing itself is the pure
topology and measure theory of `Langlands.Topology.OrbitGluing`.

## Right translation of adelic cosets

An adelic coset is given by its local representatives over flat, surjective,
locally finitely presented covers of the adelic spectrum.
The module `AdelicTranslate` defines `AdelicCoset.translate c g` by
multiplying these representatives on the right by \(g\in G(\mathbb A_F)\).
Its existence and uniqueness lemmas give `isTranslate_iff`, which identifies
`AdelicCoset.IsTranslate` with the graph of `translate`. Applying
`AdelicCoset.mem_translate` on each test scheme proves the right action
laws `translate_translate` and `translate_one`. Thus `translateEquiv g` is
a bijection with inverse `translateEquiv g⁻¹`.

## Orbit charts

Let `P : AdelicPair R` be a connected enlargement, with comparison bijection
\(e\) between adelic cosets and the Galois-fixed classes of invariant
geometric cosets (`AdelicPair.Comparison`). For a representative \(x\) with
invariant coset, `orbitMap e x` sends the class of \(g\in H(\mathbb A_F)\) in
the fibre \((x^{-1}Ax)(\mathbb A_F)\backslash H(\mathbb A_F)\) to the adelic
coset corresponding under \(e\) to the class of \(xg\).

- `invariant_mul_extend`, `fixedOf`, `fixedOf_eq_iff`: right translates of an
  invariant representative are invariant, and two invariant representatives
  have the same class exactly when they differ on the left by a point of the
  image of \(A\).
- `orbitMap_injective`: the chart is injective, since the fibre is the
  quotient by the stabilizer.
- `presents_iff_orbitMap`: if \(e\) matches presentations (`P.Presents`),
  then \(xg\) presents \(c\) exactly when the chart sends the class of \(g\) to
  \(c\). `eq_orbitMap` concludes that any map with this property, in
  particular the map in `MeasuredFibre`, is the chart.
- `extend_j` shows that applying the inclusion \(j\) commutes with scalar
  extension. Together with `AdelicPair.presents_translate` from
  `AdelicTranslate`, this proves `orbitMap_translate`. Right translation by
  \(g\in G(\mathbb A_F)\) corresponds in every chart to right translation of
  the fibre by the image of \(g\) in \(H(\mathbb A_F)\).

## Transitions

If the charts of \(x\) and \(y\) meet, `orbitMap_meet` gives
\(h\in H(\mathbb A_F)\) with \(y = a\,x h\) for a point \(a\) of the image of
\(A\). Then conjugation by \(h\) maps the stabilizer of \(y\) onto that of
\(x\) (`mem_stab_iff_of_meet`, `stabConj`), and
`orbitMap_mk_of_meet` shows that the chart of \(y\) is the chart of \(x\)
after left multiplication by \(h\).

`measurePreserving_stabConj`: when the stabilizers are closed and the family
\(m\) of stabilizer measures satisfies `AdelicPair.IsTransport`, this
conjugation carries \(m_y\) to \(m_x\). This is the transport condition of
`AdelicTransport.lean`.

`transitions_orbitMap`: let the fibres carry measures \(\nu_x\) compatible,
in the sense of the Weil formula `QuotientIntegration.IsCompatible`, with a
left-invariant measure on \(H(\mathbb A_F)\) and with \(m_x\). Then the charts
satisfy `OrbitGluing.Transitions`. The homeomorphism of fibres and the
equality of quotient measures come from `conjugateMeasure`
(`ConjugateMeasureStatement`, proved in the Library).

## Measures in one enlargement

- `rightInvariant_regular_of_isConnectedTamagawa`: a connected Tamagawa
  measure on \(H(\mathbb A_F)\) is a Haar measure. It is right invariant
  because it is a multiple of Haar measure and `adelicHaarUnimodularity`
  makes Haar measure on the adelic points of the connected reductive
  enlarged group right invariant. It is regular.
- `exists_measures`: assume a comparison bijection, a countable set of
  representatives whose orbits cover all adelic cosets, closed stabilizers, a
  connected Tamagawa measure and a transported family of stabilizer measures.
  Then some topology and measure satisfy `P.Measures`. The compatible
  quotient measures on the fibres exist by `compatibleMeasureExists`. The
  charts then have transitions, and `OrbitGluing.exists_isGlued` glues them.
- `measures_unique`: with closed stabilizers, two topologies and measures
  satisfying `P.Measures` agree once connected Tamagawa measures on
  \(H(\mathbb A_F)\) and transported families are unique. The fibre measures
  agree by `IsCompatible.unique`. The topologies agree by
  `OrbitGluing.topology_eq_of_isOpenEmbedding`, and the measures by
  `OrbitGluing.IsGlued.measure_eq`.
- `regular_invariant_of_measures`: with closed stabilizers, a topology and
  measure satisfying `P.Measures` are regular in the sense of
  `CosetMeasure.Regular` and invariant in the sense of
  `CosetMeasure.Invariant`. The fibres are Hausdorff, locally compact and
  second countable, and their compatible measures are regular and positive
  on open sets. The properties then follow from `OrbitGluing`. Right
  invariance of the compatible measures and `orbitMap_translate` make each
  `translate g` a measure-preserving homeomorphism, by
  `OrbitGluing.IsGlued.continuous_measurePreserving` applied to \(g\) and
  \(g^{-1}\).

These results take the comparison, the countable cover, the closed
stabilizers, the connected Tamagawa measure and the transported family as
hypotheses. They do not compare the measures obtained from two different
enlargements.
