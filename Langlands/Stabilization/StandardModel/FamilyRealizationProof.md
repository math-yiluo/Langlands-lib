# Proof of the comparison on the original companion action

`familyRealization` first applies the joint lifting criterion to each simple
member and obtains identity separation on every target. These facts let
`FamilyLocalVanishingStatement` control the discrete trace sum and its
enlargement by the difference of traces. `FamilyComparisonStatement` gives a
surjective projection, one choice of packet signs and the corresponding
ordinary and doubled readiness criteria. The discrete trace presentation
identifies the ordinary left side on a compatible family $A$ with
$$
L(A)=\sum'_b J.\mathrm{traced}(t_0,c_0,b,A).
$$
Thus any supplementary identity for the ordinary side passes directly to
the first vanishing criterion.

Fix a simple member $j$, its unitary representation $\pi$ and the commuting
involution $R_0$. By continuity and finite-level admissibility, the assumed
`CompanionRealizationStatement` gives integrated operators $I(f)$ for the
specified Haar measure. For each Hecke bound, a single finite-dimensional
space contains the images of all $I(f)$ at that bound. This choice precedes
the two product identities. Apply `ComparisonPlaces` to $j$ and the empty
set of required places. The resulting localization contains $j$ and supplies
the product datum there. With Hecke nonvanishing, identity separation, the
trivial central subgroup and unitarity, `CompanionDecompositionStatement`
then gives a Hilbert sum decomposition of $\ker(R_0+1)$.

Use that decomposition, the uniform ranges and the two product identities
at component $1$ in the doubled readiness criterion. This gives surjectivity
at $j$ and uses the same packet signs as the ordinary comparison.
`FamilyCompanionStatement` identifies both forms on all symmetric tests and
splits the enlarged left side into the ordinary sum and the additional
piece. Substituting the twisted trace for the operator form in that piece
gives, with $A_j$ the projection of $A$ at $j$,
$$
L(A)+\tfrac18\bigl(\operatorname{tr} I(A_j)
                  -\operatorname{tr}(R_0 I(A_j))\bigr).
$$

The second vanishing criterion now applies to a supplementary identity
for this expression. In each case the identity must be a finite expansion
on products at the critical place with coefficients zero on central lifts.
It forces every coefficient in the expansion to vanish, empties the selected
simple fibres and makes their operator traces zero on all tests. In the
enlarged case it also gives a zero negative space and equality of the two
forms at $1$. The intertwiner of `C.companion R₀ hR hc` is definitionally
$R_0$, so the conclusion $R_0=1$ holds on the original Hilbert space.
