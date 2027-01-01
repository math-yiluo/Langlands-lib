# The boundary from invariant adelic classes to the localization kernel

For a torus $T$ over $F$, write $C_T^0$ for its invariant geometric adelic
classes. The map `FixedBoundary.toFixed` extends an adelic point to the
geometric adeles and takes its class. Write $I_T$ for its image. This map is
natural in $T$ and has kernel $T(F)$. Indeed, if an extended adelic point is
diagonal, injectivity of the diagonal map makes the corresponding geometric
point Galois invariant. Descent gives a rational point, and injectivity of
adelic extension gives equality over the adeles. Conversely a principal
adele extends to a diagonal point.

`Rel` associates a fixed class $m$ to the degree-one class of a cocycle $z$
if some geometric adelic lift $x$ of $m$ satisfies

$$ \operatorname{diag}(z_\sigma)=x\,\sigma(x)^{-1}. $$

Fixedness puts these products in the image of the diagonal. Pulling them back
along an inverse on that image gives a locally constant function, since the
orbit of $x$ is locally constant. Injectivity of the diagonal proves the
cocycle law. This gives `of_fixed`. Conversely, the witnesses of adelic
triviality of any element of `ShaOne` give such a lift and cocycle. Projecting
the equation shows the lift has fixed class (`of_sha`). Applying a morphism
to both witnesses preserves the relation (`Rel.pushforward`).

For a second lift $y$ with cocycle $w$, a cohomology relation
$w_\sigma=a^{-1}z_\sigma\sigma(a)$ makes
$x^{-1}\operatorname{diag}(a)y$ fixed. It descends to an adelic point $b$
whose class is the ratio of the two fixed classes. Conversely, if the ratio
comes from $b$, then $x\operatorname{ext}(b)y^{-1}$ is diagonal. Its preimage
$a$ gives the cohomology relation. This proves `eq_iff`, and comparison with
the identity gives `neutral_iff`.

These facts give a bijection $C_T^0/I_T\simeq\operatorname{ShaOne}(T)$ and
hence the index of $I_T$. For $f:S\to T$, `relative_index` restricts that
bijection for $S$ to the image of $f^{-1}(I_T)$ in $C_S^0/I_S$. By naturality
and the neutral class test it corresponds to the locally trivial classes
whose image in $H^1(F,T)$ is neutral. The relative index of $I_S$ in
$f^{-1}(I_T)$ counts this image by the kernel formula for the quotient map.
