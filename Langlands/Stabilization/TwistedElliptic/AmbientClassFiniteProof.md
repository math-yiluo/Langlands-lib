# Finiteness of the ambient abelianized adelic class group

`ambientClassFinite` proves `AmbientClassFiniteStatement` of
`EllipticIndexInputs`. For a torus resolution $R$ of a homomorphism $i$ from
a smooth affine group to a connected reductive group, `R.AmbientClassH1`
is finite. This is the ambient finiteness assertion associated there with
Labesse's remark after Théorème 3.5 (2001, p. 425). The argument uses
finite Galois cohomology and the explicit complex of adelic classes.

For a torus $U$ over a number field $F$, let $X=X_*(U_{\bar F})$ with
its action by $\Gamma=\operatorname{Gal}(\bar F/F)$. At each finite
Galois level $L$ containing a splitting field, `ClassBounds.models` uses
`tensorValue` to embed
\[
   C_L\otimes X_*(U_L)\longrightarrow C(U),
\]
where $C_L$ is the idele class group of $L$ and $C(U)$ is `Adelic.Classes U`.
`LevelTensor` gives injectivity and coverage of the level classes, and
`tensorValue_rho` gives equivariance. `fundamentalTate` supplies the Tate
class for $C_L$.

For $G_L=\operatorname{Gal}(L/F)$, `AmbientBounds.h1_card` identifies the
size of the first cohomology of this tensor representation with the size
of the torsion subgroup of the cocharacter coinvariants. Extension to
$\bar F$ is an equivalence of cocharacter lattices since $U_L$ is split.
It intertwines the actions along the surjection $\Gamma\to G_L$, so
`torsionTransport` identifies these torsion groups with the fixed group
$(X_\Gamma)_{\rm tors}$. In degree two `AmbientBounds.h2_card` bounds
the size of the $n$-torsion by $n^{\operatorname{rank} X}$ for $n>0$.
Both bounds are independent of $L$.

`ClassCochainBounds` transfers the two estimates to finiteness of
$H^1(\Gamma,C(U))$ and $H^2(\Gamma,C(U))[n]$. Apply the first result
to $T$ and the second to $T_{\rm sc}$ with the integer $n$ furnished by
`resolutionQuasiSection`. The calculation in `ConeFiniteness` bounds the
kernel and image of projection from the total group to degree two, as
assembled in `finite_ambientClassH1_of_inputs`. The argument uses the
cover and maximal tori recorded in the resolution itself. It works in
the universe of $F$ throughout.
