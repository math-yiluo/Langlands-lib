# The marked torus and the stable centralizer in an endoscopic group

The module proves three geometric facts about the marked maximal torus
$i:T_H\to H$ of an elliptic pair and the stable centralizer
`EllipticEndoscopy.stableGroup` of a point $\gamma=i(c)$ of it. They are used in
the proof of [`EndoscopicAutomorphismGeometryStatement`](EndoscopicAutomorphismGeometry.md). The
facts are first proved for a connected reductive group $G$ with a maximal torus
$j:T\to G$ over a field $k$, in the namespace `StableGroupTorus`.
Then they are transported to $H_{\bar F}$ with the
maximal torus $i_{\bar F}$. This torus is maximal by
`maximalTorusBaseChangeForward`. Throughout, the stable centralizer is that of
[`StableCentralizerStatement`](StableCentralizer.md) for the identity twist, and
the input from `stableCentralizer` is the inclusion of the image of
$C(t)^\circ(k)$ into its rational points, where $C(t)$ is the centralizer of $t$
(`Centralizer.full`).

## A maximal torus over a field

* For a smooth affine group $H$, `neutral_lift` shows that a morphism
  $y:V\to H$ from a connected $k$-scheme $V$ sending some $k$-point $e$ of
  $V$ to $1$ factors through $H^\circ$. Its image is
  connected and meets the neutral component, so it lies in the connected
  component of the identity, which is the range of $H^\circ\to H$
  (`IdentityComponent.range_identityComponentι`). The factorization is
  `FiniteEtaleImage.liftOver`.
* By `torus_commute` and `torus_mem_full`, points of $T$ commute after applying $j$,
  so $j$ itself, as a point of $G$ with values in $T$, lies in the centralizer
  $C(j(b))$ for every $b\in T(k)$.
* In characteristic zero `torus_mem_stablePoints` puts $j(s)$ in the stable centralizer of $j(b)$ for
  all $s,b\in T(k)$. The factorization $T\to C(j(b))$ of $j$ sends $1$ to $1$,
  and $T$ is connected, so by `neutral_lift` it factors through
  $C(j(b))^\circ$. Hence $j(s)$ is the image of a rational point of
  $C(j(b))^\circ$.
* For $k$ algebraically closed, `exists_of_commute` shows that a rational
  point $m$ of $G$ that commutes with every
  $j(s)$, $s\in T(k)$, lies in $j(T(k))$. The two morphisms
  $T\to G$, $x\mapsto m\,j(x)$ and $x\mapsto j(x)\,m$, agree on rational points.
  Since $T$ is smooth, hence reduced (`isReduced_of_smooth_over_field`), they
  agree (`hom_ext_rationalPoints`). So $m$ lies in the scheme-theoretic
  centralizer `torusCentralizer j`, which is the range of $j$ by
  `maximalTorusCentralizer`.
* `exists_normalize` assumes $k$ algebraically closed of characteristic zero.
  If $g\,j(s_1)\,g^{-1}=j(b)=t$, there are $h$ in the stable
  centralizer of $t$ with $h\,t\,h^{-1}=t$ and an automorphism $e$ of $T$ with
  $\operatorname{Int}(hg)\circ j=j\circ e$. Both $j$ and
  $\operatorname{Int}(g)\circ j$ land in $C(t)$. For the latter map,
  $g\,j(x)\,g^{-1}$ commutes with $g\,j(s_1)\,g^{-1}=t$. Since $T$ is connected,
  both factor through $C(t)^\circ$ (`IdentityComponent.factor`). They are maximal
  tori there by `IsMaximalTorus.of_comp`, applied to the closed subgroup
  $C(t)^\circ\to G$. `maximalTorusConjugacy` in $C(t)^\circ$ gives
  $g_0\in C(t)^\circ(k)$ and $e$ with
  $\operatorname{Int}(g_0)\circ\operatorname{Int}(g)\circ j=j\circ e$. The image
  $h$ of $g_0$ in $G$ centralizes $t$ and lies in the stable centralizer.

`constantPoint_map`, `toGrpIso` and `conj_map_of_eq` translate the relation
$\operatorname{Int}(x)\circ j=j\circ e$ into the relation
$x\,j(s)\,x^{-1}=j(e(s))$ on rational points.

## For the marked torus

For an elliptic pair `A`, write $i$ for `A.M.incl`, the map from the geometric
points of the marked torus to those of the endoscopic group. `A.H.Acts m ω`
means $m\,i(a)\,m^{-1}=i(\omega(a))$ for all $a$. The geometric points are read as
rational points of the base change through `geomEquiv` and
`geomEquiv_symm_onPoints`.

* `incl_mem_stableGroup` gives $i(a)\in I_{i(b)}$ for all $a,b$, from
  `torus_mem_stablePoints`.
* `exists_incl_of_acts_one` applies `exists_of_commute` to a geometric point
  $m$ with `A.H.Acts m 1`. Such a point centralizes the marked torus and
  equals $i(b)$ for some $b$.
* If $g\,i(c_1)\,g^{-1}=i(c_2)$, `torus_normalize` gives $h\in I_{i(c_2)}$
  centralizing $i(c_2)$ such that $hg$ acts on the marked torus by some
  $\omega$. This is `exists_normalize`, with $\omega$ the automorphism of
  geometric points induced by $e$.
