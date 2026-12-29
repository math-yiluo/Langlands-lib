# Naturality of the special and pre-endoscopic transports

`Langlands.Stabilization.TwistedElliptic.transportNaturality` proves
`TransportNaturalityStatement` from `AdmissibleTripleInputs`. Write $C'$ for
the special transport from $X$ to $Y$ and $C$ for the pre-endoscopic
transport from $I$ to $J$. For alignments $a,b$ and any of their lifts
$\ell_a,\ell_b$, put $P_a=\ell_a.\mathrm{toEndoscopic}$ and
$P_b=\ell_b.\mathrm{toEndoscopic}$. The assertion is

$$
C(P_a(z))=P_b(C'(z))
$$

for every degree-zero class $z$ of the special complex of $X$, provided
the special comparison uses $x$ and $x^{-1}$ carries the source torus to
the target with the map $w$ underlying $C$.

This is a compatibility needed to compare characters in Labesse,
*Stable twisted trace formula: elliptic terms* (2004), §IV.3. It combines
the abelianized comparison used in Definition IV.3.1 on p. 517 with the
factorization on p. 518 in the setting of Proposition IV.3.4 on p. 519.
The proof below derives the compatibility in the three-term complexes
of `RationalTransport` and `EndoscopicTransport`. The two `Transports`
hypotheses supply the existence and choice independence of the transports.

## Choosing comparisons with common torus maps

Choose a lift $p$ of $w$ using `PreIndex.Canonical`. Its conjugator
`p.x` and $x^{-1}$ give the same conjugation on the source torus. Indeed,
`Carries.trans` shows that $x\,p.x$ carries the torus to itself with the
identity map on its target. By `carries_refl_iff` it belongs to the torus
and hence centralizes it. This proves `same_conj`.

Use $a,b$ to express the three maps of $p$ on $T,T_{\mathrm{sc}},V$
in the coordinates of the special resolutions. The conjugation
$g\mapsto x^{-1}gx$ identifies their stable groups by
`Identifies.innerComparison` and `InnerComparison.subgroupIso`.
`GeometricCovers.exists_of_square` lifts the resulting square to the
simply connected covers of the derived groups.

To obtain the remaining map on $S_{\mathrm{sc}}$, `stable_iso` restricts
the isomorphism of stable covers. A point of the source covering torus
projects into $T$ by $r f$, and its image in $V$ is trivial by the
complex identity. These properties persist under the three chosen maps.
On the target side, `geometricExact` identifies the image of the point
in the ambient group as a point of the toral part. The closed embedding
of the stable group and `toralPart_comap_derived` then put the point
of the stable cover in the target covering torus. Geometric point
containment gives a factorization through this closed torus because
the source torus over the algebraic closure is smooth, hence reduced
and locally of finite type.
Maximality makes the factorization an isomorphism. `GeometricCovers.onT`
and injectivity of the embedding of $T_{\mathrm{sc}}$ in the ambient
cover give the square with $f$. Thus `exists_fitting` produces a special
alignment $q$ with adjusting element $1$.

## Transporting the corrections

Choose a correction $(Z,V_\bullet,W)$ for $q$ using the special
canonical transport. Write $a_T,a_B,a_C$ for the three coordinate maps
from the source pre-endoscopic tori to the special tori, in the order
$T,T_{\mathrm{sc}},V$, and similarly for $b$. Let $j_b$ be the leftmost
map of $\ell_b$. On geometric tori `pushCorrection` takes

$$
 Z_\sigma^p=j_b\circ Z_\sigma\circ a_T,\qquad
 V_\sigma^p=b_B^{-1}\circ V_\sigma\circ a_C,\qquad
 W_{\sigma,\tau}^p=j_b\circ W_{\sigma,\tau}\circ a_C .
$$

Composition with these fixed maps preserves local constancy. The torus
and quotient squares for $a$ give the condition on central points.
The square for $j_b$ identifies its composite into the target
$T_{\mathrm{sc}}$ with $b_B^{-1} f_Y$. Applying $b_T^{-1}$ to the
special discrepancy identity now gives the displacement identity for
$p$. Applying $b_B^{-1}$ to the second correction identity gives the
corresponding identity for $W^p$. The coordinate maps commute with the
Galois actions since they are defined over the ground field.

## Comparing degree-zero classes

Choose induced cochain transports $\varphi$ for $q$ and $\psi$ for $p$
with these corrections. Their actions on classes are $C'$ and $C$ by
canonicity. It suffices to compare them on the image of `a.toSpecial`.
Indeed, `Alignment.exists_fixed_map` and `Alignment.anisotropic_of_fixed_map`
use ellipticity of the source endoscopic torus to give anisotropy of
$X$'s covering torus. The vanishing in degree two from `preCharacter`
then gives surjectivity by `Alignment.surjective_toSpecial` and
`adelicCoefficient`. No additional ellipticity hypothesis on $X$ is needed.

For a class of the source torus complex, `Lift.factor` identifies its
image under `a.toSpecial` followed by $P_a$ with `toPre`. Both inclusions
put $1$ in degree $-2$. Hence the leftmost component maps of $\varphi$
and $\psi$ act only on $1$. The correction terms into that degree still
contribute. On adelic representatives, `compare_b` and `compare_c`
cancel the changes of coordinates on the last two components.
`compare_U`, `compare_V` and `compare_W` use the displayed formulas and
Galois equivariance, with the square for $a_B$ and $a_T$ in the case
of $U$. The corrected triples therefore agree component by component
after projection by $P_b$, as shown in `compare_on_torus`. Passing to
classes and using surjectivity proves the asserted identity.
