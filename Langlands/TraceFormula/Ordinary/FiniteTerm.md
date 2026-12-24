# A projected summand with finite profiles

Fix one index \(i\) in the ordinary trace family of a `DiscreteComponent`
and a radius \(t\). The hypothesis throughout is finite dimensionality of
the compact profiles of this summand at this radius. The other indices
may be left untreated.

`termSupport` consists of the selected classes with nonzero coefficient
for this index and the prescribed central character. This support is
taken before applying the Weyl weight or collecting coefficients. A class
in it can disappear from the support of the full distribution.

The translate space of a norm-one lift is finite-dimensional by
`TraceTerm.finite_translateSpace`. Applying the translate estimate to the
singleton family with weight one proves `term_traceClass`. The isotypic
expansion then gives trace class on each model in `termSupport`.
`term_expansion` applies the central projection theorem to the singleton
family, proving integrability on the quotient by principal points and
an absolutely convergent character expansion. The inclusion of the
support into the central selection omits only terms with zero coefficient.

`termAt` is the complex linear form on the level test space obtained by
using the lift of the adelic unit extension. Its linearity follows by
adding and scaling the character expansions and using trace class on
the support. `termAt_lift` allows any lift with the same projection since
every character on the support has the same value there.
`termAt_spherical` applies `CentralDatum.Level.hasSum_unramified` to
restrict the expansion to classes unramified outside the level's places.
