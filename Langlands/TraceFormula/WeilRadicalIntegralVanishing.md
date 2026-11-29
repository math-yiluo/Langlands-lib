# Vanishing of test-function radical integrals under Weil restriction

`WeilRadicalIntegralVanishingStatement` compares the radical integral
condition for a test function over a number field `L` with the same
condition over `K` for its adelic pullback by Weil restriction along
`L/K`. The groups are affine and locally of finite type. The assumptions
are the parabolic dynamic statement, connected reductivity on both sides,
and an isomorphism over `K` with the Weil restriction of the upper group.
If the integrals on all two-sided translates of all proper rational
parabolic radicals over `L` vanish, the corresponding integrals of the
pulled-back function over `K` vanish.

`weilRadicalIntegralVanishing` uses `exists_upper_parabolicRadical`
to find an upper partner for a given lower parabolic radical and
`weilRadicalAdelicEquiv` to identify their adelic points. The normalization
of radical Haar scales by a finite nonzero measure factor. Under the
radical isomorphism its pushforward is a scalar multiple of the upper
radical Haar by regular Haar uniqueness. Change variables and transport
both translates through the ambient adelic group isomorphism. The
resulting integral is the scalar times the given upper integral.

The condition is the radical integral condition of the cuspidal image
argument in Getz–Hahn, *An Introduction to Automorphic Representations*
(2024), Lemma 16.4.2, printed p. 430. The Weil transfer of that condition
is derived from the parabolic correspondence and adelic comparison in
`GroupSchemeWeilParabolicTransport`.
