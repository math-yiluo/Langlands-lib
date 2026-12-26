# Removing the auxiliary elliptic condition

`SharpRemovalStatement` gives the argument for (4) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.8.1,
pp. 1241–1243. It starts after the propagation argument of X.3.4. Fix an
infinitesimal character \(\nu\) and a large level \(V\) containing the
ramification set. The local sets \(W_p\) in `Sharp.RestrictedAt` are
classes for which the comparison of the two traces at \(\nu\) holds on
pure tests at \(V\cup\{p\}\), with all other factors free. They may be
empty at places where no local information is available.

`Sharp.AuxiliaryPlaces` requires that for each \(\chi\in C(V)\) there is
a place \(p\notin V\) with trivial component \(\chi_p\) at which \(W_p\)
contains the elliptic kernel in one of the presentations of `SharpAuxiliary`.
This incorporates the place selection input of X.8.1. The discrete comparison
on invariant classes and the endoscopic comparisons are those of
`SharpDiscrete` and `SharpFamily`. Under these hypotheses the discrete
level sum equals the weighted endoscopic sum at \(V\), and the two traces
at \(\nu\) agree on every pure representative there.

For arbitrary tests with the level units, a separate approximation input
`Sharp.PureDensity` suffices. At the compact types of the test, its vector
of irreducible character values must lie in the closure of the complex span
of such vectors for pure representatives of those types. The topology is
pointwise on the spectrum, so this asks for simultaneous approximation on
every finite collection of irreducibles. It is independent of both coefficient
systems. With this hypothesis the statement gives equality on all tests with
the level units. It makes no assertion that every smooth test is algebraically
a finite sum of pure tensors.
