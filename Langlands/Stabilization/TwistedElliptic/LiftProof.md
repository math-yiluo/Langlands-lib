# Lifting a geometric comparison to the four tori

`geometricLift` proves `LiftStatement` from
[EndoscopicTransportReduction](EndoscopicTransportReduction.md). Given good
pre-endoscopic indices and a geometric comparison, it constructs a
`PreIndex.Lift` over the algebraic closure. This is the geometric step in the
transport of [EndoscopicTransport](EndoscopicTransport.md). The proof uses the
conjugating element and the match of endoscopic pairs in `Related`. It does
not require the condition on the Galois discrepancy or construct a correction.

## Maximal and quotient tori

Let $x$ carry the comparison $w$. Conjugating the first maximal torus by $x$
gives the same geometric points as the second maximal torus, by both
directions of `Carries`. The tori are smooth and hence reduced over the
algebraic closure. The lemma `SubgroupFunctor.range_le_of_algClosed_points`
therefore gives both inclusions of the represented subgroups. The two closed
immersions with equal range give an isomorphism $t$ of the maximal tori.

The isomorphism $e$ of coinvariant tori in `MatchesRoots` acts by $w$.
Injectivity of the second torus inclusion and `Carries` show that $t$
intertwines the twists and induces $e$ under the conorms. Equality on
geometric points suffices for these identities of torus maps. Transport of
absolute root pairs along the conjugation square by `MarkedIndex.pairs_iff`
completes a [frame](MarkedFrame.md) $B$ with maps $t,e$.

For the quotient $V$ by the fixed subgroup, the given closed embedding
`image` identifies the composite of the quotient map and this embedding
with $z\mapsto z\theta(z)^{-1}$. The map $t$ intertwines these differences.
Both quotient maps are surjective on geometric points, so the closed images
agree after transport by $t$. Applying the same closed subgroup argument
produces the isomorphism $c$ of the quotients. Injectivity of the second
embedding on points gives the quotient square.

## Cocharacters and the simply connected torus

Suppose two maps from split tori induce injections on cocharacters and an
isomorphism of their targets identifies the images of these injections.
The unique lifts of cocharacters in one direction are additive by
injectivity. The resulting integral linear map is realized by a morphism
using `IsSplitTorus.exists_hom_of_cocharacterMap` from
[SplitSubtorusRetract](../../GroupScheme/Torus/SplitSubtorusRetract.md).
Applying this in both directions gives inverse morphisms, since equality can
be tested on cocharacters. This argument works even for nonsaturated images.

For the covering maps $r$, `MarkedIndex.mem_span_iff` identifies their
cocharacter images with the integral coroot spans. The frame and its inverse
preserve these spans by `Frame.map_span`. Thus the construction gives $b$
on the simply connected tori with $r' b=t r$.

## Recovering the pre-endoscopic lattice

The fixed cocharacter equivalence $m$ of [MarkedLattice](MarkedLattice.md)
transports orbit norm coroots by [MarkedOrbits](MarkedOrbits.md). To use it
for the pre-endoscopic tori, it suffices to recover generators of
`preLattice` from the endoscopic pairs. The argument uses the selection
rules of [EndoscopicRoots](EndoscopicRoots.md) and does not assume equality
of the two dual points after transport.

* A projected coroot determines its orbit. Indeed, equality of projections
  gives equality of pairings with all root orbit sums, since those sums
  descend along the conorm. Apply `orbit_of_forall_eq` to the dual twist.
  Along the orbit the coroot sum and restricted root are unchanged. Thus
  membership of an orbit's `endoPair` in `endoPairs` implies that this
  orbit itself satisfies the sign test, even if membership was witnessed
  by a different representative.
* If one restricted root is twice another, `orbit_of_forall_two` places
  the former in the orbit of the sum root of the latter. The formulas
  `Nc_pow` and `Nc_c` identify their coroot sums. Injectivity of the map
  from fixed cocharacters to the full torus identifies their norm coroots.
* A selected non-long orbit gives its norm coroot as a generator, since
  the value is $1$. A selected long orbit gives twice its norm coroot,
  since the value is $-1$. These account for all generators. For a long
  orbit of value $1$ use the short partner with the same norm coroot.
  For a short orbit of value $-1$ use the long partner. The other cases
  already have the required sign.

The frame transports the endoscopic pairs and preserves the long condition.
Consequently $m$ takes every generator into the second lattice. Applying the
argument to the inverse frame gives the reverse inclusion. On cocharacters,
`Frame.move_spec` and the square for $b$ identify transport by $m$ followed
by the fixed torus inclusion $j'$ with transport by $b$ after $j$, by
cancelling $r'$ on cocharacters. The `LatticeTorus` image and injectivity
properties now give the isomorphism $a$ for the composite maps from the
pre-endoscopic tori to the simply connected tori. Evaluating the squares
for $a$ and $b$ on geometric points completes the lift.
