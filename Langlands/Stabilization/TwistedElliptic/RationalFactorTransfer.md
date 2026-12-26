# Comparing factors at a rational change of base point

`RationalClassReductionStatement` is a sufficient condition for the class
comparison of `RationalTransportSteps`. It uses the relative torus square of
Labesse IV.1 and the change of base point of IV.2.1. The criterion on factors
is an internal formulation derived from `AdelicAbelianization`,
`ObstructionClass` and the boundary calculation in `ToralFactorTransfer`.

## Transfer of a factorization

Fix the data of `RationalPrenormData`, resolutions $T,R$ of the original and
special pairs, a corrected alignment for $g\mapsto w\psi(g)w^{-1}$ and a
transport $\varphi$ induced by it. Fix a connected enlargement $P$ on the
special side. Suppose $Q$ is any ordinary adelic pair for $T$ and $x$ presents
the adelic coset $c$ there. Take a factorization $C$ of $x$ with defects
$d,b$ whose triple is an adelic cycle.

`RationalFactorTransferStatement` asks for a point $y$ of the enlarged group
of $P$ corresponding to $c$ by the section test $g\mapsto w\psi(g)$, and a
factorization $C'$ of $y$ with defects $d',b'$ satisfying the special stable
and ambient equations. The predicate `AdelicPair.Factors.Transfers` requires
the following additional data.

* The first correction extends in the sense of `ToralExtension` to the
  adelic-class coefficients of the ambient torus of $Q$, using its Galois
  action. The maps to and from these coefficients come from $T.r$ followed
  by the inclusion into that torus, and from the projection $Q.v$.
* `Matches` holds for the coefficient projection of the source triple and
  the special triple. The input $t$ is the class of $C.t$ and $s_\sigma$
  is the class of $C.s(\sigma)$ mapped into the enlarged ambient torus.
  In particular the stable correction uses $s_\tau$ and the ambient
  correction uses $t$. All these equalities are on coefficients, before
  taking degree-zero cohomology.

The statement requires such witnesses for each of the specified choices.
It leaves their construction open.

## Reduction

The other hypotheses are `SpecialSpaceStatement` and
`TransporterClassStatement`. In the situation of
`RationalClassCompatibilityStatement`, the given correspondence identifies
$y$ as a representative of the specified point of the special space. Descent
provides a transporter and a computation of its class there. Independence
of factorization identifies that class with the one computed by $C'$, and
the transporter cycle laws allow the use of `Matches.onH0`. This gives
exactly the equality of classes required by the conclusion.
