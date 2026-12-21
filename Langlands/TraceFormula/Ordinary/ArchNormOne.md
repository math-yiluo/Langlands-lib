# Restriction to the real norm-one subgroup

Let $R$ be real reductive of inner type, $M={}^0G$ its norm-one
subgroup, $S$ the real reductive structure `R.zeroReductive hR` on $M$,
and $\zeta$ a continuous circle character on the real split component
$A_G$. Write $g=a(g)\pi(g)$ in the split product $A_G M$. The results
below specialize the inverse central character convention of Arthur,
*A stable trace formula I*, §1, pp. 13–14 of the retained PDF, to this
product. The comparisons are derived from the split product and the
function spaces in `RealReductive.ZeroGroupTestFunction`,
`RealReductive.Schwartz` and `Ordinary.Archimedean`.

## Compact support and compact types

The projection $\pi$ is open by the product homeomorphism and has kernel
$A_G$ by the factorization of $g$. For an equivariant function,
`split_compactModulo_iff` identifies compact support modulo $A_G$ with
compact support on restriction to $M$. Indeed, $\pi$ descends continuously
to the quotient. The image in $M$ of a compact support bound in the
quotient is closed and contains the support of the restriction, hence also
its closure. Conversely, map that closure to the quotient. If $f(g)\ne0$,
then $f(\pi(g))\ne0$ by equivariance, and $\pi(g)$ represents the class
of $g$.

It follows that `compact_split_eq` identifies the compact smooth carrier
with `TestFunction R (splitCharacter R ζ)`, where the character with values
in complex units is the inverse of $\zeta$. The linear equivalences
`restrictCompact` and `restrictHecke` take values in `S.smoothTestFunctions`
and `S.biKFiniteTestFunctions` respectively. Both act by restriction,
with inverse

$$
  \phi \longmapsto \bigl(g\longmapsto
  \zeta(a(g))^{-1}\phi(\pi(g))\bigr).
$$

Smoothness follows from the restriction and extension results for
`TestFunction`. The maximal compact $K$ lies in $M$ and restricts to the
maximal compact for $S$. Restriction and extension intertwine both compact
actions, so the finite spans of two-sided translates have finite-dimensional
images in either direction. These are algebraic identifications.
`split_dense_of` applies the two density statements to the open surjection
$\pi$, conditionally giving dense Hecke inclusion in the Schwartz space.

## Two choices of Schwartz weights

The mixed derivatives and polynomial weights follow the conventions of
Knapp, *Representation Theory of Semisimple Groups* (1986), p. 450,
immediately before Proposition 12.16.

* With Iwasawa data on $G$, restrict the ambient spherical function and
  Cartan length to $M$. The lemma `mixed_zero` identifies the two mixed
  derivative conventions by induction on the two words. Applying the
  common weighted supremum gives `bound_zero`. The equivalence of the
  smoothness conditions then gives `weighted_zero_eq`, an equality with
  `schwartzSubmodule d` for the trivial central subgroup of $M$.
  `seminorms_zero` identifies the real seminorms under `weightedZeroEquiv`
  after reindexing the nonnegative exponent.
* With Iwasawa data on $S$, use the weights of $S$ on $M$ and pull them
  back by $\pi$ on $G$. `Arch.SplitSchwartzStatement` asks for a continuous
  linear equivalence with continuous inverse between these Schwartz spaces,
  acting by restriction and the displayed extension. This is a statement
  only. It uses the same quotient weights on both sides and makes no
  comparison of ambient and quotient weights.
