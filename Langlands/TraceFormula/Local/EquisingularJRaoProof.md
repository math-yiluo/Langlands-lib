# Applying the Rao density in the semisimple centralizer

`equisingularJRao` proves `EquisingularJRaoStatement`. The construction
uses Ranga Rao’s density as recalled in James Arthur, *The local behaviour
of weighted orbital integrals* (1988), §5, p. 246, for the ordinary mass
condition arising from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, pp. 185–186.

Write \(P\) for the rational dynamic parabolic of \(\chi\).
`TwistedRao.density_data` chooses coordinates on the subspace of weights
at least two. `raoExponential` gives a closed embedding \(E\) there, and
`exponentialNaturality` identifies its values on the Rao domain with
\(P\)-conjugates of \(z_0\). `raoDomain_openDensity` supplies the open
domain, a determinant polynomial nonzero at some point of the domain,
and the matrix transformation laws.

The closed embedding \(j\) identifies \(P\) topologically with its image
\(Q\), preserving the modular character. Since \(j(a)^{-1}s\theta(j(a))=s\),
the map \(x\mapsto j(E(x))s\) intertwines ordinary conjugation in the
centralizer with twisted conjugation in the ambient group.
`TwistedRao.lift_action` transports the matrix laws along this map.
`TwistedRao.orbit_measure` uses `raoCovariance` and pushes the resulting
nonzero density forward along this closed embedding. Compact sets have
compact inverse images, so the pushforward is finite on compact sets.
Almost every point lies in the \(Q\)-orbit of \(zs\).

For a compact set of twisted conjugates of \(zs\), `equisingularJDescent`
controls the corresponding conjugates of \(s\) by another compact set.
`semisimpleOrbitProper` gives compact control in \(j(J(F))\backslash G(F)\).
`TwistedRao.shrink_compact` lifts this compact set and also lifts the
compact quotient \(P\backslash J(F)\). Products of representatives give
compact control modulo \(Q\). Finally `schemeCentralizer` gives the
finite index of the neutral stabilizer in the full stabilizer, and
`twistedOrbitAveraging` gives the required orbital finiteness.
