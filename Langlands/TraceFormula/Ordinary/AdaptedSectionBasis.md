# A common Hilbert basis adapted to a finite subspace

In a separable complex Hilbert space $E$, `AdaptedBasis.exists_basis`
extends an orthonormal basis of a finite-dimensional subspace $V$ to a
Hilbert basis of $E$. The resulting index set is countable and is reindexed
by a subset of the natural numbers. The original basis vectors determine a
finite set of indices. By the finite orthonormal expansion, the sum of the
rank-one projections at those indices fixes $V$.

Given a unitary identification $e:J\to E$, `pull` transports the basis to
$J$. The corresponding finite projection $P$ fixes vectors carried into $V$
by $e$, since inner products are preserved. Consequently `left` gives
$PT=T$ if $e(\operatorname{im} T)\subseteq V$, and `right` gives $TP=T$ if
$e(\operatorname{im} T^*)\subseteq V$ by taking adjoints and using $P^*=P$.

These are internal Hilbert space constructions for the test operators in
Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49,
(3.14)–(3.15). They allow the same finite index set to be used on unitarily
identified spaces of sections.
