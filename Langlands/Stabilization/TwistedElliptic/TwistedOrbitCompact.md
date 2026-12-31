# Finite integrality and fixedness tests

`OrbitInertia.finiteTests` derives uniform finite tests from `inertiaNeutral`.
Let $G$ be affine over $F$, put $G'=G_K$ for an algebraically closed extension
$K/F$, and take the twisted action and closed class of $q$ over $K$.
Assume $G'$ is locally of finite type with integral coordinate ring. Use a
smooth affine closed subgroup $H$ containing the stabilizer on field-valued
points. There are finite subsets $D\subset K$ and $S\subset F[G]$ with the
following property over algebraically closed extensions $L/K$.

Let $V\subset L$ be a valuation subring and $t$ an inertial $F$-endomorphism
of $L$. Require $D$ to be integral and fixed by $t$. For $g,y\in G'(L)$ let
$y$ correspond to the result of applying $t$ to $g$ in the original
$F$-coordinates. If the functions in $S$ are integral at $q^g$ and $gy^{-1}$
fixes $q$, then $gy^{-1}$ belongs to the image of $H^\circ(L)$. Using two
points here allows the action of $t$ to be specified even when it moves some
of $K$.

The proof argues by contradiction. Index counterexamples by pairs of finite
subsets of $K$ and $F[G]$, ordered by inclusion, and take an ultrafilter finer
than the filter of tails. Each individual coefficient is eventually integral
and fixed, and each function on the orbit point is eventually integral.
`existsNeutral` rules out such a family as follows.

* `valuedFields` produces a quotient field $U$ of the product of the fields,
  with valuation ring $W$ and induced inertial endomorphism $T$. The diagonal
  map from $K$ takes values in $W$ and $T$ fixes its image.
* `assemble` builds points over the product ring from their coordinate maps.
  The projections jointly detect equalities of points. Thus the stabilizer
  equation holds over the product and passes to $U$.
* Naturality of `Lie.affineBaseChangeEquiv` gives `orig_eval` for projection
  to a factor and `orig_map` for the quotient. Applying both identities to
  each original coordinate shows that the assembled $y$ over $U$ equals $T$
  applied to the assembled $g$. The same identities show that all original
  orbit coordinates belong to $W$. Restricting their evaluation map to $W$
  and using the base change equivalence gives an actual point of $G'(W)$.
* `inertiaNeutral` puts the difference in the neutral image over $U$.
  If every original difference were outside the neutral image, the equations
  from `awayEquations` would vanish in each factor, hence in the product and
  in $U$. This contradiction proves `descendNeutral` and finishes the argument.
