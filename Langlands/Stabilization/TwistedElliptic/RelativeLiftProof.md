# Relative transport on the ambient torus

`relativeLift` proves `RelativeLiftStatement` from `RelativeShift`. Let
$G$ be connected reductive over a number field, $\theta$ an automorphism
and $p$ a quasi-semisimple rational point for the twist. For any two torus
resolutions $R,S$ of the stable centralizer inclusion $i:I\to G$, the
proof constructs a relative transport together with its ambient map and
correction. This is an internal consequence of geometric alignment, the
central enlargement and the Galois correction construction.

## The identity comparison

Apply `TorusResolution.alignment_of_square` to the identity maps of $G$
and $I$. Write $k\in I(\overline F)$ for the aligning point and $t_0$
for the resulting geometric isomorphism of ambient tori. Its action in
$G$ is conjugation by $i(k)$. Consequently
\[
 n_\sigma=i(\sigma(k)k^{-1})
\]
conjugates the image of $t_0(\sigma x)$ to the image of
$\sigma(t_0(x))$. These normalizers are locally constant by
`StableIndexCount.smul_locallyConstant`.

`adelicEnlargement` supplies an `AdelicPair` for $S$. Over the algebraic
closure `stableCentralizer` writes every point of $I$ in $G$ as a product
of a point of the twisted centre and a point of the neutral component of
the full centralizer. The first factor is central in $G$. The second
belongs to the image of $I^\circ$ by `range_identityComponent_full_le`.
Thus `ker_divisible_mod_center_of_product` gives divisibility of the
geometric kernel of $v_S$ modulo its central part.
`relativeLift_of_pair` uses these inputs in
`InnerCorrection.correction_of_normalizers` to obtain a correction $B$
for the alignment.

## Passing to adelic classes

`Alignment.Correction.toRelativeLift` takes the transport `B.transport`
from `InducedTransportProof`. The ambient map is induced by $t_0$. On a
class represented by $y$ the added correction is
\[
 Z_\sigma([y])=[B.Z_\sigma(\sigma y)].
\]
Local constancy follows from that of the geometric family and of the
orbit of $y$. Each of the four torus maps induces a bijection by
`classes_bijective`. The squares for $r$ and $v$ follow from `cover_wide`
and `quotient_wide`. Since $r_R$ commutes with Galois action, restriction
of $Z_\sigma$ along $r_R$ gives the transport's $U_\sigma$.

For the first action identity, `twistT_apply` expresses the Galois
translate of $t_0$ on geometric points as the product of $t_0$ with the
correction through $r_S$. `action_atWide_of_geom` gives this formula on
adelic representatives. The second action identity is `secondZ_wide`,
which relates the translate of $Z_\tau$ to $Z_{\sigma\tau}$, $Z_\sigma$
and the transport's $W_{\sigma,\tau}$ on the quotient. Projecting each
identity to classes and using quotient induction proves both laws for
every class.
