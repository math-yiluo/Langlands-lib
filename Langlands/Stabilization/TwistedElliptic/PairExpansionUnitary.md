# A unitary test for the elliptic pair expansion

`PairExpansionUnitaryStatement` tests the hypotheses of the Library formulation
of Labesse, *Stable twisted trace formula, elliptic terms* (2004), V.3.2.
This internal implication assumes the number-field analogue of the geometric
and Galois data in `SpecialPrenormRealizationStatement`. It makes no assertion
that such data exist. A realization over the reals alone would not supply
these hypotheses.

Let $F$ be a number field, $k$ its algebraic closure, $G$ connected reductive,
$\theta$ an automorphism with $1\theta$ quasi-semisimple, and $D$ a twisted
inner form relative to a quasi-split chart. Put $P=\operatorname{diag}(1,1,1,-1)$.
Suppose the following hold.

* A faithful matrix representation $\rho$ of $G(k)$ has image $\mathrm{SL}_4(k)$.
  The full geometric centralizer of $1\theta$ is exactly the inverse image of
  the subgroup preserving $P$ under $X\mapsto XPX^t$.
* There are $\sigma\in\operatorname{Gal}(k/F)$ and $a\in k$ with
  $\sigma^2=1$, $a^4=-1$, $\sigma(a)a=1$. For every $t\in G(k)$ one has
  $\rho(\sigma t)P\sigma(\rho(t))^t=P$. Transporting $D.u(\sigma)$ back to
  $G(k)$ by the geometric group isomorphism of $D$ gives the matrix
  with antidiagonal entries $(-a,a,-a,-a)$ from top to bottom and all other
  entries zero.

Then $1$ is elliptic, `SplitRegular θ` holds, and $1$ has no special prenorm
for $D$. Thus the universal existence assertion `PairExpansion.EllipticPrenorms`
fails in the universe of $F$. Assuming the rational expansion, homogeneous
measure, elliptic index, orbital sign, orbital Poisson, special pairs, special
measure and special comparison statements in that universe, the conclusion is
also `¬ PairExpansionStatement`.

The source of the implication is the degree-four calculation of
`SpecialPrenormObstructionStatement` together with detection of omitted
rational blocks in `PairExpansionDetectionStatement`. The matrix commutant
has bounded exponent, ruling out nontrivial central split subtori in both
$G$ and the stable subgroup. The direction from the pair expansion to
prenorm existence uses summability of the individual terms already included
in `PairExpansionStatement`. Thus the implication needs no separate
`SpecialFinitenessStatement`.
