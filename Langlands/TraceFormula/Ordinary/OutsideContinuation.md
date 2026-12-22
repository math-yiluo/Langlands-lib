# Continuing the outside products

In the construction of Arthur's coefficients in *A stable trace formula I. General expansions*, §3, (3.7)–(3.10) and Lemma 3.2, the initial Euler products must yield meromorphic functions with growth control. `HasContinuation f` expresses a sufficient analytic input using only values of the initial function. There are entire functions $P,Q$ of finite order, with $Q$ nonzero somewhere, such that $P(s)=f(s)Q(s)$ on some right half-plane.

`HasContinuation.partialL` keeps the values of $f$ on that half-plane and takes $P/Q$ elsewhere. The identity theorem makes $Q$ nonzero in a punctured neighborhood of every point. The resulting function therefore has the meromorphic germs of $P/Q$, including across the boundary and at zeros of $Q$. Its Euler product holds on the intersection of the two initial half-planes. The cleared identity on punctured neighborhoods gives `PartialL.FiniteOrder` by continuity at analytic points.

For a Satake family satisfying the representative bound of `OutsideFrobenius`, `Satake.Moderate.finiteOrder` applies this argument to the product for each weight in the finite indexing set. It uses the specified twist scale and fills unused coordinates by the constant one. The theorem requires the cleared continuation identities for the individual weights. It does not establish them for general automorphic data.
