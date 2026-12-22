# Counting Galois-fixed centralizer cosets

`Langlands.Stabilization.TwistedElliptic.stableIndex` proves
[`StableIndexStatement`](StableIndex.md). Let $G$ be connected reductive over a
field $F$ of characteristic zero, $K=\bar F$ and $\Gamma=\operatorname{Gal}(K/F)$.
For a rational point $p\theta$ in the twisted chart, let $C=C_p$ be the full
centralizer and $I=I_p$ the [stable centralizer](StableCentralizer.md).
The formula of J.-P. Labesse, *Stable twisted trace formula: elliptic terms*
(2004), Corollary III.1.3, p. 497, is

$$
 \underbrace{\#(I(K)\backslash C(K))^\Gamma}_{\widetilde\iota}
 =\underbrace{\#(I(F)\backslash C(F))}_{\iota}\,
  \underbrace{\#\ker\bigl(H^1(F,I)\to H^1(F,C)\bigr)}_{j}.
$$

The proof works for every $p$ with $I$ defined by the schematic image of
$(C\cap Z(G))\times C^\circ\to C$. For quasi-semisimple elements this is
Labesse's product description in Lemma II.1.4, p. 484. The proof uses the
image construction directly.

## The connecting map

Take $x\in C(K)$ representing a fixed coset. Its boundary
$b_\sigma(x)=x\sigma(x)^{-1}$ belongs to $I(K)$. In `lift_boundary` the
closed inclusion $I\hookrightarrow G$ gives unique lifts of the boundary
values to points of the group scheme $I$. Injectivity and Galois
equivariance reduce the cocycle law to

$$
 b_{\sigma\tau}(x)=b_\sigma(x)\,\sigma(b_\tau(x)).
$$

The orbit map $\sigma\mapsto\sigma(x)$ is locally constant by
`GaloisPoint.conjugate_isLocallyConstant` in
[`Langlands.Ngo.LieOrbital`](../../Ngo/LieOrbital.md). Local equality of
orbit values implies local equality of the lifted values, again by
injectivity. This gives the continuity required in `GaloisZ1`.

If $y=h x$ with $h\in I(K)$, then
$b_\sigma(y)=h b_\sigma(x)\sigma(h)^{-1}$. This proves both the fixed
condition for every representative and equality in $H^1(F,I)$, with change
of cochain $h^{-1}$. In $C(K)$ the change of cochain $x$ trivializes
$b(x)$. Thus `boundary_exists` gives a map $d$ into the pointed kernel
satisfying `IsBoundary`. Conversely, a representative $z$ of any kernel
class has a trivialization $t\in C(K)$ with
$1=t^{-1}z_\sigma\sigma(t)$ in $C(K)$. Thus $z_\sigma=b_\sigma(t)$
after inclusion, and the coset of $t$ maps to the given class. This is
`boundary_surj`.

## The fibre over a kernel class

Fix $Ix$ above this class. The map $r\mapsto Ixr$ from $C(F)$ lands in the
same fibre because $b(xr)=b(x)$. If $Iy$ is another point there,
`class_eq_iff` gives $a\in I(K)$ with

$$
 y\sigma(y)^{-1}=a^{-1}x\sigma(x)^{-1}\sigma(a).
$$

Consequently $x^{-1}ay$ is Galois fixed. By
[affine point descent](../../GroupScheme/AlgebraicGaloisPointDescent.md)
it comes from $r\in G(F)$. Membership in a closed subgroup can be checked
on this geometric point, since its lift through the inclusion is unique
and hence fixed as well (`mem_geo`). Applying this to $C$ gives $r\in C(F)$
with $Iy=Ixr$, proving surjectivity in `rational_factor`.

The representative $x$ is itself a stable transporter from $p\theta$ to
$p\theta$. Thus [transport of the stable subgroup](StableConjugacyProof.md)
shows that $x$ normalizes $I(K)$. For $r,s\in C(F)$ we obtain

$$
 Ixr=Ixs \iff xsr^{-1}x^{-1}\in I(K)
         \iff sr^{-1}\in I(F),
$$

where the last step uses `mem_geo` for $I$. In `fibre` this gives the
claimed bijection with $I(F)\backslash C(F)$.

## Finiteness and the count

In `finite_components` choose a representative for each fixed coset and
take its class in the [finite rational component quotient](../../GroupScheme/IdentityComponentRationalQuotient.md)
of $C_K$ over $K$. Equality of two such classes puts the quotient of the
representatives in $(C_K)^\circ(K)$. By compatibility of the identity
component with field extension (`neutral_after_extension`), it belongs to
$C^\circ(K)$ and hence to $I(K)$ by
[`neutral_le_stable`](StableCentralizerProof.md). The chosen map is therefore
injective. The identity gives a fixed coset, so the fixed set and its image
under $d$ are finite and nonempty. This proves positivity of both
$\widetilde\iota$ and $j$. Decomposing the fixed set into the fibres of
$d$ and applying the fibre bijections gives the displayed product formula.

## Stable invariance

Let $q=x^{-1}p\theta(x)$ with $x$ stable and write $\psi(t)=xtx^{-1}$.
The theorem `stableConjugacy` identifies $C_q(K)$ and $I_q(K)$ with
$C_p(K)$ and $I_p(K)$ by $\psi$. Suppose $y\in C_q(K)$ represents a
fixed coset. For each $\sigma$, put $a=b_\sigma(x)\in I_p(K)$ and
$u=\psi^{-1}(a^{-1})\in I_q(K)$. In `transport_fixed` the discrepancy
of conjugation with the Galois action is computed as

$$
 b_\sigma(\psi(y))=\psi\bigl(yuy^{-1}b_\sigma(y)\bigr)\,a.
$$

Since $y$ normalizes $I_q(K)$ by the same self-transport argument as in
`fibre`, this lies in $I_p(K)$. Conjugating chosen representatives thus
produces fixed cosets at $p$. Equality of their images implies equality
of the original cosets by transport of $I_q(K)$, giving an injection in
`transport_le`. Symmetry of stable conjugacy supplies the reverse
inequality of the finite counts.
