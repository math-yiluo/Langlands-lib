# Clearing the poles of a pair of standard operators

Fix cocharacter parabolics with a common Levi over a nonarchimedean local
field, and a compact open subgroup giving the two Iwasawa decompositions.
The Levi representation has `LeviNormalization` (in particular it is
irreducible and square integrable modulo the specified split center) and
an invariant positive form. Write $P/r$ and $S/s$ for `ContinuedPair`
operators between the two compact pictures in opposite directions.
`CommonClearingStatement` assumes that on their common regular region
both composites are scalar with the same value $a/b$, where $a,b$ are
nonzero regular functions and $b$ has no zeros on that region. These
scalar hypotheses are the first part of the conclusion of
`CommonScalarStatement`.

`HasCommonClearing` asserts the existence of the following data on the
unramified character torus.

* There is a presentation $n/d$ of the inverse scalar, with $na=db$ and
  $d$ nowhere zero on the unitary torus.
* There are pole presentations $P'/r'$ and $S'/s'$ of the two operators,
  with global cross identities $rP'=r'P$ and $sS'=s'S$. Write $U,V$ for
  the remainders of the respective denominator factorizations. Both
  remainders are nowhere zero on the unitary torus.
* A single product $Q$ of unitary basis pole factors and polynomial
  operator families $N,M$ satisfy
  $$ UQP'=r'N,\qquad VQS'=s'M,\qquad Q^2\mid n. $$
  Thus $N/U$ and $M/V$ present the two operators multiplied by $Q$.
* The unitary parameters where $n,r,s,r',s'$ are all nonzero are dense in
  the unitary torus. Some $C\ge 0$ satisfies $|Q|^2 |d|\le C |n|$ at
  **all** unitary parameters.

This formulation combines the pole presentations obtained by clearing
zero fibers with the two norm identities from `CommonRegularStatement`
and inverse regularity from `CommonInverseStatement`. It adapts the
argument of `DynamicCommonLeviPairPoleClearing` to parabolics whose
unipotent radicals may intersect nontrivially.
