# Adjoining the exceptional character sum on the original families

The theorem `exceptionalExpansion` proves `ExceptionalExpansionStatement`
from the module `Langlands.Stabilization.StandardModel.ExceptionalExpansion`.
The analytic input is in the three hypotheses of the statement:
`ExceptionalLeviStatement` gives the nonnegative scales and the packet sum
of the correction, and `CompanionTraceStatement`, applied to
`HilbertSumTraceStatement`, gives the character expansion of each
negative space. The rest is bookkeeping with finite sets and sums over the
disjoint union `E.I ⊕ (Σ i, (B i).I)` of old and new indices.

## The models

For each packet member `i`, the assertion `CompanionAction.Characters` of
`CompanionTraceStatement` for `T i` and the decomposition `B i` supplies
test actions on the summands, their topological irreducibility, the
identity of each trace with the trace of the doubly compressed induced
operator, and the sum
$$
 \sum_l \tfrac14\operatorname{tr}\pi_l(f)
 = \tfrac18\bigl(\operatorname{levi}(f)-\operatorname{twisted}(f)\bigr).
$$
The first three of these are the fields of `FamilyCompanion.Models`. The
summability of the norms in `Characters` is not used.

## Finitely many summands on a bound

Fix a packet member with action `T` and decomposition `B`. The private
lemma `block_value` shows that the compression of `T.induction.act f`
to the negative space and then to a summand `B.W l` acts on a vector $x$
of that summand as `T.induction.act f` itself. By `B.intertwines` each
`T.induction.π g x` lies in the summand, so the composite of the two
orthogonal projections and the two inclusions fixes it. Since
`T.induction.act f x` is the integral of `f g • T.induction.π g x`
(`TestAction.integrated`), the composite commutes with the integral and
fixes this vector as well.

`finite_hits` shows that for a finite-dimensional subspace $S$ only
finitely many summands contain a nonzero vector lying in $S$. Choose one
such vector in each of them. By `B.sum.OrthogonalFamily` the chosen
vectors are pairwise orthogonal and nonzero, hence linearly independent
in $S$, and a linearly independent family in a finite-dimensional space
is finite.

`range_on_family` turns `FamilyCompanion.FiniteRange` into a statement on
a family bound `d : A.FamilyBound`. If the coordinate `e` is active in
`d`, the bound `d.bound e` gives a finite-dimensional $S$ containing the
images of all members on families in `d`. Otherwise the member of each
such family is zero, its integrated operator is zero, and $S=\bot$ works.

`trace_support` combines the three lemmas. For a summand outside the
finite set of `finite_hits`, the compressed operator is zero: a nonzero
value at some $x$ would by `block_value` be a nonzero vector of the
summand in $S$. By the trace field of the models, the trace of the model
operator then vanishes on every family in `d`.

## Boundedness and finite support

`has_bound` shows that every compatible family `Y` lies in some family
bound: the set of coordinates with nonzero member is finite by the
definition of compatible families, and membership of each member in its
Hecke space supplies a bound at each coordinate.

`active_on_family` turns `Active` into a statement on a family bound:
the bound at `e` gives a finite set `U` of packet members outside which
the induced operators vanish; if `e` is not active, the member is zero,
every induced operator is zero and `U = ∅`.

In `bounded`, for a family bound `d`, take the finite support `s` of the
old terms from `E.Bounded`, the set `U` of `active_on_family` and, for
each `i`, the finite set `V i` of `trace_support`. The finite set
`s.disjSum (U.sigma V)` contains the support of every term on every
family in `d`. For an old index this is the boundedness of `E`. A new
index `⟨i, l⟩` has term
$\operatorname{scale}(P,c,i)\cdot\frac14\cdot\operatorname{tr}\pi_{i,l}$.
If `i ∈ U` and `l ∉ V i` the trace vanishes by `trace_support`; if
`i ∉ U` the induced operator is zero, so is its compression, and the
trace field of the models gives zero.

The main theorem derives the pointwise finite support of the terms from
`bounded` and `has_bound`. The same two lemmas, with
`active_on_family`, give the hypothesis `ExceptionalLevi.Supported` for
the members `FamilyCompanion.member E e`.

## The presentation

In `presents`, the ordinary pieces `some j` are presented by `E.Presents`:
new indices have part `none`, so their indicator terms vanish, and the
sum over the disjoint union restricts to the sum over `E.I` (`onlyLeft`,
which uses `Function.Injective.tsum_eq` for `Sum.inl`).

For the extra piece `none`, multiply the character sum of each packet
member by $\operatorname{scale}(P,c,i)$; this is the term
`ExceptionalLevi.contribution` of that member. The packet sum of
`ExceptionalLeviStatement`, under the hypotheses `Expansions` and
`Supported`, gives the sum of these contributions as
`correction Q c Y`. `HasSum.sigma_of_hasSum` combines the inner and
outer sums into a sum over `Σ i, (B i).I`; its summability hypothesis
follows from the finite support of the terms. Old indices have part
`some _`, so their indicator terms vanish, and the sum over the disjoint
union restricts to the sum over the new indices (`onlyRight`).

The main theorem assembles the scales, the models, the presentation,
the boundedness and the finite support. It raises `maxHeartbeats` to the
finite value 600000.
