# Proof of the companion expansion

The theorem `familyCompanion` proves `FamilyCompanionStatement`. It
applies the component identification in `CompanionTraceStatement` with
the two assumed product identities. This gives the untwisted and twisted
traces on every test and the quarter-trace formula, so the extra piece is
one quarter of the negative trace. The character expansion in that
statement, for the given decomposition `B`, gives irreducible models with
the required compressed traces. After the twisted trace is replaced by
the operator form, its sum is the extra piece. Composing the projection
with the family equivalence `E.families` preserves surjectivity.
`spectralWith` keeps the member map of `Q`, so `Q.embeds` gives the
embedding, and summing over `Option` separates the extra piece from the
old total.

For `presents`, the summation index is a disjoint sum. At `some g`,
the filtered summand is zero on every right index. Restricting the sum
to the left injection therefore recovers the given presentation at $g$.
At `none`, restriction to the right injection recovers exactly the
quarter-weighted character sum. The restrictions use the support
condition in `Function.Injective.tsum_eq`.

For the support assertion, `block_value` identifies the image of a
compressed operator in the induction space. The composite of the two
orthogonal projections and inclusions fixes every group translate of a
vector in the block, by intertwining. It commutes with integration as a
continuous linear map. Thus the image in the ambient space equals the
original test operator applied to that vector.

On a family bound there is a common finite-dimensional range $S$ by
`FiniteRange` at the active companion coordinate. At an inactive
coordinate every test is zero and one takes $S=0$. Only finitely many
blocks can intersect $S$ nontrivially. Indeed, one nonzero vector from
each intersection gives an orthogonal, hence linearly independent,
family in $S$. By `block_value` all the other compressed operators vanish,
so their traces vanish too. `bounded` takes the disjoint union of these
finitely many possible indices and the finite ordinary support.
