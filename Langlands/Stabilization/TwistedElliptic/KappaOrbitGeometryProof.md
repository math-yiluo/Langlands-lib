# Recovering the fixed centre and descending the orbital weights

`kappaOrbitGeometry_of_orbits` proves `KappaOrbitGeometryReductionStatement`
from `KappaOrbitGeometry`. It uses the coset, abelianization and homogeneous
measure statements and the three quasi-semisimple orbit conditions there
as hypotheses. This is a reduction of the geometry needed for the rational
κ-orbital integrals of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), §V.2, p. 524. The argument for the central averaging of
§V.1 uses the Library's logarithmic formulation of split regularity.

## Logarithms without an adelic representative

Write $H$ for the character logarithm of $G(\mathbb A)$, with values in
the real dual $V$ of the rational characters. Set $D=\theta_*-1$ on $V$.
Suppose a coset $c$ has endpoint $\delta$ for the rational point $p$.
`Kappa.log_endpoint` proves that for some $\ell\in V$,

$$
H(\delta)-H(p)=D\ell.
$$

Choose a local section $x$ over a faithfully flat, locally finitely
presented cover $a:U\to\operatorname{Spec}\mathbb A$. Pullback on
$\mathbb G_m$-points is injective since the underlying map is an
epimorphism of schemes. On adelic $\mathbb G_m$-points take the
logarithm evaluated at the identity character. In `extend_log` the
additive group of the reals is divisible, so Baer's extension property
extends this homomorphism along pullback to a homomorphism $L$ on
$\mathbb G_m(U)$. By functoriality of the character logarithm, applying
$L$ to the pullback of $\chi(y)$ gives $H(y)(\chi)$ for every rational
character $\chi$ and adelic $y$. Define $\ell(\chi)=L(\chi(x))$. This
is additive in $\chi$ by `GroupScheme.evalHom`. Apply the character and
then $L$ to the local identity

$$
a^*\delta=x^{-1}(a^*p)\theta(x).
$$

The right side gives $-\ell(\chi)+H(p)(\chi)+\ell(\chi\circ\theta)$,
which proves the asserted formula. Only existence of this extension is
needed, and the proof imposes no topology on the points over $U$.

## Joint properness

Let $q:V\to V/\ker D$ denote the quotient, $d:V/\ker D\to V$ the
factorization of $D$, and $B$ the induced endomorphism on the quotient.
By `SplitRegular`, $B$ is a unit. `Kappa.exists_fixedProjection` uses

$$
P=1-d B^{-1}q.
$$

It acts as the identity on $\ker D$ and kills $D(V)$ since $qD=Bq$.
It is continuous by finite dimensionality. `Kappa.exists_centreSection`
chooses a split component of $G$ and uses `characterRestriction` to
apply `PositiveRealTorus.logSection`. The resulting continuous map
$s:V\to G(\mathbb A)$ satisfies $s(H(z))=z$ on the positive centre.

`Kappa.proper_centre_mul` works for any proper map $e:X\to G(\mathbb A)$
with $H(e(c))-v\in D(V)$ for a fixed $v$. Define

$$
Z(y)=s(P(H(y)-v)),\qquad r(y)=(Z(y),Z(y)^{-1}y).
$$

If $z$ belongs to the positive fixed centre, its logarithm is fixed.
Hence $Z(z e(c))=z$, and composing the joint map $(z,c)\mapsto z e(c)$
with $r$ gives the product of the centre inclusion and $e$. The inclusion
is proper by `closed_twistedCentre` and `splitCentreStatement`. The
product is proper, so the continuous joint map into the Hausdorff
adelic group is proper by `isProperMap_of_comp_of_t2`.

For an elliptic point, quasi-semisimplicity is part of `IsElliptic`.
The endpoint existence assertion of `AdelicCosetStatement` verifies the
equation for the chosen endpoint. `Kappa.proper_of_endpoint` applies
`AdelicEndpointProperStatement` to that map and uses the preceding
argument with $v=H(p)$ for the second properness assertion.

## Open orbits

`Kappa.continuous_of_measures` applies to a connected enlargement $P$
computing the given coset measure. Each coset lies on an orbit of the
adelic points of the enlarged ambient group. The corresponding map
factors into the quotient by the stabilizer and an open embedding by
`AdelicPair.MeasuredFibre`. Continuity on the presenting group descends
along this quotient, and continuity at the given coset follows from
the open embedding.

For `Kappa.sign_of_orbit`, choose an enlargement witnessing
`IsCosetTamagawa`. The sign pulled back to the presenting group agrees
everywhere with its value at the identity by `AdelicOrbitSignStatement`.
Applying the continuity criterion with discrete target yields local
constancy. For `Kappa.pairing_of_orbit`, instead choose an enlargement
of the particular resolution used by the character, using
`AdelicCosetStatement`. The independence assertion of
`HomogeneousMeasureStatement` ensures this enlargement computes the
given measure. `AdelicAbelianizationStatement` verifies `HasAb` for the
chosen classes, so `AdelicOrbitPairingStatement` gives continuity on
each presenting group. The criterion gives continuity on the coset
space. The final theorem combines these two conclusions with the two
properness assertions.
