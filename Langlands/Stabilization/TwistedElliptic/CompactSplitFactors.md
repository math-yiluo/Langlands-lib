# Bounding a positive torus modulo the centre of a Levi

The lemmas in `CompactClasses` work over a number field $F$. They combine the character logarithm on the adeles with the simple-root coordinates of `StandardParabolicFamily.TorusFrame`. The goal is the compactness step in the rational class argument of [`ClassFinitenessProof`](../../TraceFormula/GeometricKernel/ClassFinitenessProof.md), expressed using the intrinsic positive centres of [`SplitCentre`](SplitCentre.md).

## The positive centre and rational points

`exists_centre_equiv` identifies the positive centre $A_G$ with the real dual of the rational character lattice, written multiplicatively. The bijection comes from `isLogChart_centreLog`. Its inverse is continuous because the topology on the centre is induced by the character coordinates and evaluation on every character is continuous. `centre_commutes` and `centre_map` use a split component to give centrality and invariance under every automorphism of $G$.

Let $C$ be compact. If $z x\in C$ with $z\in A_G$ and $x\in G(\mathbb A_F)^1$, then $H_G(z)=H_G(zx)$. Thus $z$ belongs to the compact inverse image $Z$ of $H_G(C)$ under the logarithmic isomorphism. Now $x\in Z^{-1}C$, proving `compact_remove`. By the product formula every principal point has height zero. Discreteness of the principal subgroup and injectivity of the principal map give `finite_principal`, finiteness of the rational points that can be translated into $C$ by $A_G$.

## A bounded factor from the roots of the Levi

Fix a family of standard parabolics and a set $J$ of simple roots. Suppose that for a positive point $a$ of the maximal split torus $T$ one has

$$l_\beta\le H_T(a)(\beta)\le L \qquad (\beta\in J).$$

`compact_torus` retains the coordinates $H_T(a)(\beta)/\operatorname{step}(\beta)$ on $J$, setting all other root coordinates and the central coordinates to zero. These vectors lie in a compact product of closed intervals, since each scale is strictly positive. The inverse frame map followed by `positiveLogEquiv` in reverse gives a continuous lift. Write $t$ for the lifted point.

The coordinates of $a t^{-1}$ vanish on $J$. Positivity turns each zero logarithm into character value one. By `exists_splitPoint` this quotient lifts to the positive part of the split component of $M_J$. The compatibility square in the parabolic family gives $i(a)=j(w)i(t)$, where $j$ includes $M_J$ in $G$, $w\in A_{M_J}$ and $i(t)$ ranges in a compact set. This argument also covers $J=\varnothing$.
