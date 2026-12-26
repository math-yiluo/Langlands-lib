# Elliptic orbital integrals on norm-one restrictions

Let $H=G(\mathbb A)^1$ and use `Ordinary.Truncation.restrictions`, the
image on $H$ of the adelic test space. Fix truncation data, a based twist
preserving the given pair and transporting the parabolic data, and the
trivial twisting character. `Data.restrictedFunctional` evaluates the
integrated geometric kernel on the smooth lift of a restriction. It is
complex linear at every truncation parameter.

For an elliptic coarse selection, `Data.restricted_elliptic` proves

\[
 J_S^t(f) = \sum_j \operatorname{vol}(\Lambda_j\backslash C_j)
     \int_{C_j\backslash H} f(x^{-1}d_j\theta(x))\,d\dot x.
\]

Here $d_j$ are rational representatives, $C_j$ are the full twisted
centralizers in $H$, and $\Lambda_j$ are their rational stabilizers.
`normOneOrbitalMeasures` uses counting measure on these stabilizers and
Haar measure on $H$, with one common centralizer measure in each pair
of compatible quotients. The formula holds for every compatible choice,
with existence, finite covolumes and integrability proved. For each
compact support bound in $H$, the proof takes a common compact bound on
the smooth lifts and uses the finite family for that enlarged bound.
For a strongly regular elliptic class, `Data.restricted_regular` uses a
single representative for all tests.

These formulas follow from the corresponding adelic expansions. The
central average of the smooth lift restricts to $f$ by `average_liftTest`,
so each term is `TwistedGeometricMeasures.term` on $f$ itself.

For the identity twist, `Data.restrictedFunctional_identity` identifies
the functional at the Weyl origin with `normOneEvaluation` for every
allowed coarse selection, using the ordinary degree formula.
`normOneTwist_refl` identifies the automorphism of $H$ with the identity.
`Data.ordinary_elliptic` therefore gives the sum of ordinary
`orbitalIntegral` terms. `Data.ordinary_regular` expresses `Data.valueOn`
of an adelic test as the single covolume times the ordinary orbital
integral of its restriction.
