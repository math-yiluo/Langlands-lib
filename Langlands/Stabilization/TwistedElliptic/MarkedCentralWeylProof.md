# Reflections of the stable centralizer on the marked torus

`markedCentralWeyl` proves `MarkedCentralWeylStatement`. The argument implements
the endoscopic root test in the proof of Labesse, *Stable twisted trace
formula: elliptic terms* (2004), Lemma II.4.4, pp. 495–496. It works over
the algebraic closure of the number field.

Write $S$ for the geometric marked torus, $i$ for its inclusion into the
endoscopic group $G$, and $s$ for the section corresponding to `c` under
`geomEquiv`. For the identity twist, the fixed subgroup of conjugation by
$i(s)$ is the scheme centralizer $C$ of that point. This follows on every
test scheme by multiplying the fixed-point equation on the right by $i(s)$.
`StableGroupTransport.stable_points_product` expresses each point of the
stable centralizer as a central point times a point of $C^\circ$. The
central point acts trivially by conjugation. Conversely, taking the central
point to be the identity includes each point of $C^\circ$ in the stable
centralizer. This gives the same set of automorphisms of the marked torus.

`Ngo.DualCentralizer.structure_of_centralizer` gives reductivity of
$C^\circ$ and a factorization $i=j\circ t$, with
$t:S\to C^\circ$ and $j:C^\circ\to G$. The torus is maximal in
$C^\circ$ by maximality in $G$. The Lie algebra of the centralizer is the
image of the differential of $j$ by `lie_eq_range_identityComponent`.
Thus `Ngo.DualCentralizer.root_support` identifies the roots of $t$ with
those of $i$ trivial on $s$. The character value in the statement agrees
with this section test by `GeometricRoot.symm_geomEquiv` and
`Ngo.DualCentralizer.value_eq_one`. The ambient Weyl image is finite, so
`IsRootDatumOf.coroot_eq_of_comp_of_finite_weylImage` identifies the two
coroots above every common root. This proves the equality of sets of pairs
for an actual root datum of $C^\circ$ and the indicated subset of the
endoscopic pairs.

Finally, a point of $C^\circ$ inducing a torus automorphism normalizes
$t$ because normalization can be checked after the monomorphism $j$.
`GroupScheme.weylGroup` identifies its action on characters with a Weyl
group element of the chosen root datum. The product of reflections on
geometric points furnished by `WeylPoints.exists_iso_of_mem_weylGroup`
has the same action on characters. Characters determine automorphisms of
the split torus, and injectivity of the marking identifies the two actions
on points. In the other direction, the root datum provides a normalizing
point for each reflection. Composing with $j$ gives a witness acting as
that reflection on the marked torus. Subgroup closure yields the claim.
