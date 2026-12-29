# The common Haar measure on the positive twisted centre

`splitMeasureStatement` proves `SplitMeasureStatement` by applying
`splitMeasureStatement_of_inputs` in `SplitMeasureReduction` to
`splitCentreStatement`, `stableSplitComponent` and `ellipticCharacter`.
The common normalization is the one in Labesse, *Stable twisted trace
formula: elliptic terms* (2004), Proposition V.1.2, p. 523.

For the ambient group and for the stable centralizer of each
quasi-semisimple point, the character logarithm gives coordinates on the
positive centre. In the centralizer case, `stableSplitComponent` gives
finite generation of the rational character group and shows that
restriction to the split component has torsion kernel and finite-index
image. Thus restriction induces an isomorphism on real duals. For either
group $H$, the unique split Haar measure gives the logarithmic unit box
for every basis modulo torsion the mass
$1/|X_F(H)_{\mathrm{tors}}|$.

At an elliptic point $p$, a split component of the stable centralizer
$I_p$ is also a twisted split component in $G$. By `splitCentreStatement`
its positive image in $G$ is the positive twisted centre $A_L$.
The finite index of the image of $X_F(G)\to X_F(I_p)$, proved by
`ellipticCharacter`, lets the reduction recover the logarithm on the
positive centre of $I_p$ from the ambient logarithm. The map onto $A_L$
is therefore an isomorphism of topological groups.

For two elliptic points, `ellipticCharacter` also identifies their
integral character groups compatibly with restriction from $G$. Under
transport through $A_L$, corresponding bases give corresponding boxes,
and the torsion subgroups have equal order. Uniqueness on each positive
centre then gives the same measure on $A_L$ from every elliptic point.
Even one such point determines the measure uniquely, since pushforward
along the inclusion of the closed subgroup $A_L$ into $G(\mathbb A_F)$
is injective. If there is no elliptic point, compatibility is vacuous and
the reduction uses `Measure.haar` on the locally compact group $A_L$.
