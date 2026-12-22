# The relative pairing at a translated dual point

`RelativeComparisonStatement` is the local cohomology calculation in Arthur,
*A stable trace formula I. General expansions*, §9, pp. 122–125. It uses
the triple construction of Langlands and Shelstad, *On the definition of
transfer factors*, §§3.4 and 4.1, proof of Lemma 4.1.A.

## Input coordinates

Take $\Gamma$ to be the local Galois group. `PairedTorus` uses a commutative
group of geometric points with Galois action and a dual group of complex
points. Its pairing is on locally constant first cohomology and fixed dual
points. `PairingMap` supplies the naturality law. These are the properties
of Tate–Nakayama duality used here, formulated for general groups with
the indicated structures.

The three `TorusLeg`s $X,Y,W$ stand for the local pair, the initial global
base pair at this place and the new global base pair at this place.
The points $k_X,k_Y,k_W$ are the images of the lifted semisimple elements
in the duals of the adjoint tori, with $k_X$ taken **before** translation.
The cochains $v$ have values in the simply connected preimages of the tori.
The construction permits different inner components at the different pairs.

For each ordered pair $ij$, `RelativeInvariant` uses the two maps to
$U_{ij}=(T_{i,\mathrm{sc}}\times T_{j,\mathrm{sc}})/\{(z^{-1},z)\}$.
It specifies the cocycle with coordinates $(v_i^{-1},v_j)$ and the fixed
dual point with coordinates $(k_i,k_j)$. Thus $a,b,c$ use $XY,YW,XW$
respectively. In particular $c$ uses the **mixed** point (9.11).
`TripleInvariant` supplies the maps from the three quotients to the
quotient by $(z^{-1},zw^{-1},w)$ of the triple product, with their agreements
on the factors and restrictions on the dual side. Its `diagonal` identity
requires the triple of Galois differences to die in the dual quotient, as
it does for a common central translation.

`AdjointProjection` gives the projection from $U_{XW}$ to $T_{X,\mathrm{ad}}$,
the class represented by the projection of $v_X$, and the dual inclusion
of the central parameter group $Z$ in the first coordinate. `FramePairing`
records the image of that cocycle in the adjoint Levi as
$h u(\sigma)\sigma(h)^{-1}$, where $u$ is the projected frame cocycle.
Its `natural` law is the maximal torus compatibility of Kottwitz, *Stable
trace formula: elliptic singular terms*, Theorem 1.2, (1.2.2), restricted
to $Z$. The theorem uses these maps and equations as inputs. It does not
construct the tori or the duality isomorphisms.

## Output and ordering

The mixed pairing is $a.value\,b.value$, and the projected class in
the Levi is $[u]$. For $t$ with coordinates $(k_X z,k_W)$ the pairing is
$$
\langle[(v_X^{-1},v_W)],t\rangle
   = K_L([u])(z)^{-1}\,a.value\,b.value .
$$
The inverse is forced by the first coordinate of (9.9) with the same
pairing used for the torus and the Kottwitz map. This follows the explicit
first-coordinate inverse in Arthur, *On the transfer of distributions:
weighted orbital integrals*, §2 (2.4) and §8, pp. 79–80. In *General
expansions*, pp. 123 and 125, the character is written with positive
exponent while the cochain in (9.9) still has first entry $v_i^{-1}$.
In the coordinates here the positive exponent corresponds to translating
by $z^{-1}$, or equivalently using the reciprocal character for forward
translation. Both conventions give the same orbit sum under inversion of
its finite indexing group.
