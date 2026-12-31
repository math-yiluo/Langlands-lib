# The unitary obstruction to simultaneous elliptic stabilization

`ellipticStabilizationCounterexample` proves
`EllipticStabilizationCounterexampleStatement`, the negation of the Library's
simultaneous stabilization proposition in universe zero.

## A necessary geometric condition

`ellipticStabilization_geometricallySpecial_one` works over any number field.
Assume simultaneous stabilization, `SplitRegular θ`, ellipticity of the
identity and triviality of `positiveTwistedCentre θ`. Suppose the geometric
twisted orbit of the identity in the quasi-split chart contains no special
point. The identity is quasi-semisimple by ellipticity. Thus
`SpecialSupport.isolation_one` supplies a single adelic neighbourhood of
it excluding every point with a special prenorm locally everywhere, for
all choices of the stable model, torus resolution and enlargement.

On that same neighbourhood `ellipticStabilizationSupport_one` supplies just
such a point. This support implication uses the trivial character and the
family of zero endoscopic tests. A nonnegative test concentrated near the
identity can detect its elliptic class, while every translated matching
integral vanishes if all special endpoints are excluded. The triviality
of the positive twisted centre removes the central translate in the support
condition. The contradiction forces `D.GeometricallySpecial 1`.

## The example over the rationals

Apply `pairExpansionUnitaryGeometric`. In its rational example the identity
is elliptic, the twist is split regular and its positive twisted centre is
trivial. Yet for every special point $q$ and every geometric $x$, the
translate of the geometric identity by $x$ is different from $q$. The
necessary condition supplies an $x$ whose translate is itself special.
Taking that translate as $q$ contradicts the asserted inequality.

This argument tests simultaneous stabilization directly. It needs no
identification of the special point's cochain with a prescribed cochain
and makes no use of an expansion in rational special pairs.

## Where the comparison loses the elliptic class

The first obstruction is the restriction of the source orbital integrals
to **special points**. `OrbitalAverage.MatchesAtConorms` compares integrals
for each `AdmissibleTriple` and each linked rational point. Before the link
or the choice of a chart enters, `AdmissibleTriple.pair` already requires
an `AdmissiblePair` whose `SpecialData` includes `D.IsSpecialPoint`.
By contrast the elliptic trace includes the class of the rational identity
by ellipticity alone. One would need the special locus to detect this class
even to obtain the necessary support condition above.

The failure can be localized inside the definition of specialness.
`D.IsSpecialPoint q` asks for some `LPair D` at $q$ satisfying `LPair.Special`.
The descent equation of the pair and the inner action of its cochain on
the stable subgroup already yield `SpecialPrenormObstruction.geometric_factor`.
In the unitary example the resulting norm condition fails. This precedes
any demand for a common transporter for the point and cochain, a torus
alignment, or a normalized measure. Allowing more conorm links while
retaining the same special source integrals cannot detect a test supported
in the excluded neighbourhood.

For comparison, Labesse, *Stable twisted trace formula: elliptic terms*
(2004), Definition V.4.1, p. 528, asks for existence of a matching
function at elliptic rational conorms of $L$-special elements. Definition
IV.3.3, p. 519, also uses special elements in admissible pairs. The
intended coverage of rational classes comes from Theorem III.4.9,
p. 509, invoked at the start of the proof of V.3.2, p. 527. A special
prenorm in the sense of III.3.3 and III.4.3, pp. 501 and 504, would in
particular give a special point in the geometric orbit. It is this weaker
consequence that fails for the Library data.

The Library asks for the formula for every fixed matching family and
compares corresponding split translates. Here `OrbitalAverage.at_one`
and `OrbitalAverage.of_trivial_centre` make the translated and untranslated
tests equivalent. The zero family is an actual witness. Thus mere
existence of a matching family would not rule out the test. The conclusion
proved here concerns `EllipticStabilizationStatement.{0}` alone. It does
not decide the separate pair expansion proposition or establish a
counterexample to the printed Theorem V.4.2, p. 529.
