# Comparison of resolutions through their fixed subgroups

This is the reduction of the equality in Labesse IV.1.3 to the geometric
comparison on ambient tori. For a resolution $R$, `FixedDiagram` records
endomorphisms $w$ of $T_{sc}$ and $u$ of $T$ with $rw=ur$, together with
an instance of `MovingPair` in which $q$ and $v$ divide out the respective
fixed subgroups.

## Construction

Suppose $u$ is the restriction of an ambient endomorphism and the toral
centralizer $S$ is the intersection of $T$ with the ambient fixed
subgroup. The lemma `comap_eq` identifies its inverse image on $T$ by
cancelling the inclusion of $T$. Thus $v$ is the desired fixed quotient.
Suppose also that the fixed subgroup of $w$ is represented by a closed
torus $K$, and that subtori of $T_{sc}$ mapping into $S$ are anisotropic.
The relation $rw=ur$ puts the image of $K$ in $S$, giving anisotropy.
`exists_of_fixed` takes the quotient by $K$ using `torusClosedQuotient`.
The descended map and exactness on classes follow from
`FixedProjection.factor` and `TorusQuotient.classes_exact`.

## Comparison

Given two such diagrams, let `PairLift` supply the geometric maps $a,b$
and correction $Z_\sigma$ on the ambient pairs. Assume only the
intertwining identity $bu=u'b$ in addition to the data of `PairLift`.
The square for $a,b$ gives $aw=w'a$ after composition with $r'$. The
Galois defect formula for $b$, applied at $u(x)$ and at $x$, gives
$Z_\sigma u=w'Z_\sigma$ after the same composition. In `sc` and
`correction`, divisibility of geometric points and the common exponent
bound for the kernel of $r'$ remove this composition.

Consequently both isomorphisms and the correction descend. Their square
and Galois defect formula can be checked on lifts along $q$ and $v$
respectively. The projected differential has bounded geometric kernel by
`FixedProjection.bounded`. This constructs the projected `PairLift`, so
`PairLift.comparison` gives the comparison of complexes. Finally `d_eq`
uses `movingPairComparison`, assuming the simply connected tori of
the two stable centralizers are anisotropic.
