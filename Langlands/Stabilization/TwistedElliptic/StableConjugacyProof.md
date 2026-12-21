# Stable conjugacy and transport of centralizers

`Langlands.Stabilization.TwistedElliptic.stableConjugacy` proves
[`StableConjugacyStatement`](StableConjugacy.md). Let $G$ be connected
reductive over a field $F$ of characteristic zero. In the rational chart
with automorphism $\theta$, write $C_p$ for the full centralizer of
$p\theta$, $D_p=C_p^\circ$ and $Z_p=C_p\cap Z(G)$. The
[stable centralizer](StableCentralizer.md) $I_p$ is the schematic image of
multiplication $Z_p\times D_p\to C_p$.

The conventions follow J.-P. Labesse, *Stable twisted trace formula:
elliptic terms* (2004), Definition III.1.1, Lemma III.1.2 and the proof of
Corollary III.1.3, p. 497. Lemma II.1.4 on p. 484 gives the product
description for quasi-semisimple elements. The proof here works for the
specified image construction at arbitrary $p$. It requires no comparison
with the simply connected cover of Definition II.1.3.

## Transport on all test schemes

Set $K=\bar F$ and suppose $q=x^{-1}p\theta(x)$ for $x\in G(K)$ and
$p,q\in G(F)$. Write $\psi_x(t)=xtx^{-1}$, pulling $x$ back along the
structure map of each test scheme over $K$. The defining equalizer of
$C_q$ gives

$$
 t\in C_q \quad\Longleftrightarrow\quad q\theta(t)q^{-1}=t
 \quad\Longleftrightarrow\quad
 p\theta(\psi_x(t))p^{-1}=\psi_x(t).
$$

This proves `full_transport`. Intersecting with the centre gives
`central_transport`, since conjugation fixes central elements.

For `neutral_transport`, conjugate the universal point on
$\operatorname{Spec}K\times_F D_q$. This gives a map into $C_p$ by
`full_transport`. The source is connected by geometric connectedness of
$D_q$, and the identity section over $K$ maps to the identity. Thus its
image lies in the connected component of the identity in $C_p$. The
inclusion of $D_p$ is an open immersion, so the map factors through it.
Pulling back this factorization gives the assertion for any test scheme,
including disconnected ones.

Conjugation therefore carries the product map for $q$ into $I_p$.
To pass to the image, `image_transport` uses the quasi-compact,
schematically dominant projection $Z_q\times D_q\to I_q$. It remains
schematically dominant after the flat extension to $K$. The universal
conjugation map on $(I_q)_K$ factors through the closed immersion
$I_p\hookrightarrow G$ after precomposition by that projection. Hence
it factors before precomposition by
`exists_over_factor_of_schematic_precomp`. This step avoids choosing
lifts of arbitrary test points to the product. Applying the result to
$x^{-1}$ gives the reverse inclusion in `stable_transport`.

## Equivalence and the inner discrepancy

Write $a_\sigma(x)=x\sigma(x)^{-1}$. For a stable transporter these
elements lie in $I_p(K)$. The identity is a transporter from $p$ to
itself. Reversing a transporter and composing two successive transporters
use the identities

$$
 \psi_x(a_\sigma(x^{-1}))=a_\sigma(x)^{-1},\qquad
 a_\sigma(xy)=\psi_x(a_\sigma(y))a_\sigma(x).
$$

Since $\psi_x$ carries $I_q(K)$ onto $I_p(K)$, these identities prove
symmetry and transitivity in `stable_equivalence`. Multiplying out the
boundary also gives the discrepancy on the entire geometric group,

$$
 \psi_x(\sigma(t))=a_\sigma(x)\,\sigma(\psi_x(t))\,a_\sigma(x)^{-1}.
$$

## The map from fixed cosets

For $y=hx$ with $h\in I_p(K)$, the endpoints of $x$ and $y$ agree
because $I_p\subseteq C_p$. Moreover
$a_\sigma(y)=h a_\sigma(x)\sigma(h)^{-1}$. Restriction along the
coefficient automorphism preserves the subgroup defined over $F$, so the
transporter condition holds for every representative if it holds for one.

If $x$ is stable, $x$ and $\sigma(x)$ represent the same coset. Their
endpoints are Galois conjugates, hence the endpoint is fixed.
`rational_endpoint` applies
[`GaloisPoint.mem_range_extend_iff_algebraic`](../../GroupScheme/AlgebraicGaloisPointDescent.md)
to the affine group $G$ to obtain a rational point. Extension of points
is injective, so this point is unique. In `fixed_cosets` the resulting
map on $H^0(F,I_p\backslash G)$ is surjective because a witness for
stable conjugacy gives a fixed coset. Finally `geomFull_iff` identifies
$x^{-1}p\theta(x)=p$ with $x\in C_p(K)$. Thus the fibre at $p$ consists
exactly of the fixed cosets represented in $C_p(K)$.
