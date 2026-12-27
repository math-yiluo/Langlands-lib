# Subgroups and conjugations in two central enlargements

The relation `AdelicPair.Aligned` from `AlignedPoints` allows comparison of
the subgroups in `AdelicCosets` and of the two kinds of `LiftedConjugation`
in `AdelicAbelianization`. All arguments here are consequences of those
definitions, the maximal torus centralizer theorem and fppf descent for
subgroup membership.

## Stabilizer and torus

Write $x=zj_P(g)$ on a test scheme, with $z$ in the auxiliary torus.
Membership of $x$ in any subgroup containing that torus is equivalent to
membership of $g$ in the inverse image under $j_P$. The enlarged stabilizer
contains the auxiliary torus by `P.contains`. So does the maximal torus by
`maximalTorusCentralizer` and centrality. Their inverse images are the
original stabilizer and the original maximal torus by `P.restrict` and
`P.restrictT`. For aligned points, choose $g$ locally in common, apply the
criterion on both sides and descend membership along the cover. As alignment
also respects products, inverses and the embeddings of the original group,
it carries the condition `P.Presents` to `Q.Presents` on every test.

For aligned torus points, write the common $g$ locally as the image of $r$
in the original torus. In the first torus the ratio of the first point to
$\iota_P(r)$ lies in $S_P$, since its image is in the auxiliary torus and
`P.intersection` identifies $S_P$ with the stabilizer intersection. This is
the kernel of $v_P$, so the quotient value is $v_R(r)$ by `P.v_spec`. The
second point has the same value. Cancelling the covering epimorphism gives
`Aligned.quotient`.

## Commutation and lifts

The equality $x=zj_P(g)$ and the monomorphism $j_P$ show that $x$ commutes
with $j_P(b)$ exactly when $g$ commutes with $b$. Choose $g$ locally and
cancel the covering epimorphism to transfer commutation with $j_P(b)$ to
commutation with $j_Q(b)$. For general test points in the second group,
factor them locally as a central point times $j_Q(b)$. When testing the
centralizer of the stabilizer, the criterion above ensures that $b$ lies in
the original stabilizer. This proves preservation of the center and the
centralizer of the enlarged stabilizer.

Both cover maps factor through the embeddings of the original group. The
same local lift on the same fppf cover therefore satisfies the required
centrality or centralizer condition after changing enlargements. The
conjugation equation in the cover stays unchanged. Finally, alignment is
preserved by Galois action since this is pullback on the coefficient scheme.
