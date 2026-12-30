# Geometric character values under transport of special points

`SpecialTate.character_eq` supplies the character comparison used to match
roots for elliptic admissible triples. It implements the passage from a
character of the relative complex to a character of the fixed cocharacter
lattice in J.-P. Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §IV.3, pp. 516 and 518, for the comparison in Proposition IV.3.4,
p. 519. The proof adapts the calculation of [FixedTateTransportProof](FixedTateTransportProof.md)
to the special-point complexes.

Let $U,V$ be admissible triples, with special resolutions $R_U,R_V$ and fixed
covering tori $P_U,P_V$. Suppose $C$ is a canonical comparison of these
resolutions that carries the character of the special pair of $U$ to the one
of $V$, so $\chi_V(Cz)=\chi_U(z)$. Fix an alignment $b$ for this comparison.
Write $i_U:P_U\to R_U.\mathrm{Tsc}$ for `arrow U`, the fixed-torus inclusion
followed by the covering-torus isomorphism of the triple. Define $i_V$ likewise.
The map `moved U V b` is the composite $m=b_B\circ i_U$ over $\bar F$, where
$b_B$ is the middle map of $b$. For geometric cocharacters satisfying
$m_*\nu=(i_V)_*\nu'$, the conclusion is
$$
 \bar\kappa_U(\nu)=\bar\kappa_V(\nu').
$$

## Comparing the two cocycles

Canonicality provides a correction $B$ for $b$ and an induced transport
$\varphi$ on cochains. The last differential $v_U\circ r_U$ kills $i_U$ by
the alignment square and the fixed-torus equation. Consequently the term of
`Alignment.Correction.actB` through $v_U$ is trivial on this torus. The other
term gives
$$
 \sigma(m)=m+f_V\circ a_\sigma,\qquad
 a_\sigma=B.Z_\sigma\circ r_U\circ i_U,
$$
where $f_V$ is the first differential of $R_V$. Apply
[SpecialTateLattice](SpecialTateLattice.md) with $j=i_V$ and $f=f_V$ to
obtain a common anisotropic torus $S$, two rational maps $p,q$, a common lift
$x$ of the cocharacters and a geometric correction $k$.

Take the Tate–Nakayama class of $x$ using `geometricCharacter`. By `preCharacter`
its images under $p,q$ are Tate classes of $\nu,\nu'$. Represent the class on
$S$ by a locally constant one-cocycle $z$. The maps `fromFixed` and `toSpecial`
put its images in the middle coordinates of total cycles, with both outer
coordinates trivial. Write $P,Q$ for the maps on adelic classes induced by
$i_U\circ p,i_V\circ q$, and $h$ for `FixedTate.onClasses k`. Evaluating the
two identities for $k$ on adelic classes gives
$$
 \varphi.b(P(t))=Q(t)\,f_V(h(t)),\qquad
 \sigma h(t)=h(\sigma t)\,\varphi.U_\sigma(P(t)).
$$
Here $f_V$ also denotes the induced map on classes. By `FixedTate.compare_middle`,
the ratio of the transported cycle and the target cycle is the boundary of
$(h\circ z,1)$. Thus their classes agree. Canonicality identifies the induced
map in degree zero with $C$. Finally `induces` evaluates each geometric character
on its Tate class, `restricts` expresses that evaluation through the special
character, and the hypothesis on $C$ gives the asserted equality.
