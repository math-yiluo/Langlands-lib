# Regularity of the inverse common Levi scalar

Use two cocharacter parabolics $P,Q$ with the same Levi $M$ in a
connected reductive group over a nonarchimedean local field. Fix a
compact open $K$ giving both Iwasawa decompositions and a smooth complex
representation of $M$ with `LeviNormalization` and an invariant positive
Hermitian form. In particular the inducing representation is irreducible
and square integrable modulo the given split center.

Let $T(z)$ and $S(z)$ be the two `ContinuedPair` operators on compact
pictures, from $P$ to $Q$ and back. Suppose $a,b$ are nonzero regular
functions on the complex torus of unramified characters of $M$. On the
intersection $U$ of the displayed regular regions assume
$$
 b(z)\ne0,\qquad S(z)T(z)=(a(z)/b(z))\,1.
$$
Only the composite on the compact picture for $P$ is assumed scalar.

`CommonInverseStatement` gives three conclusions.

* The rational function $a/b$ has a dense rank-one product. This means
  that some fraction representing it has nonzero numerator and denominator
  on a dense open set. There its value is a nonzero constant times a
  finite product of functions. Each factor has its own integral splitting
  of the valuation lattice with first block of rank at most one. It is
  invariant under translations from the complementary block whenever
  both arguments lie in the set.
* There is a single $C\ge 0$ such that $a(z)\ne 0$ and
  $|b(z)/a(z)|\le C$ at every unitary $z\in U$.
* The rational function $b/a$ is regular at **every** unitary character,
  including those outside $U$. At each such point the function admits
  a fraction whose denominator is nonzero there. This conclusion allows
  zeros of $b/a$.

The statement is derived from the gallery scalar comparison and the
analytic estimate given by a fixed nonzero compact pairing. The
rank-one product criterion in `RationalRankOneProductDifferences`
uses the bound on a dense unitary subset to deduce regularity.
