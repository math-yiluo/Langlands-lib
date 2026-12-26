# Automorphisms fixing a point of the marked torus

The module proves the stabilizer characterization in
[`EndoscopicAutomorphismGeometryStatement`](EndoscopicAutomorphismGeometry.md).
For a point $c$
of the marked torus $T$, the elements $u\in\operatorname{Aut}(A)$ satisfying
`A.Fixes c u` already form a subgroup, so `A.autAt c`, the subgroup they
generate, consists of exactly these elements. Recall that `A.Fixes c u` asks for
$u(c)=c$ and, for every $\sigma\in\operatorname{Gal}(\bar F/F)$, that the
discrepancy $u\,\sigma\,u^{-1}\sigma^{-1}$ lie in `A.centralWeyl c`, the action
on $T$ of the elements of the stable centralizer $I_{i(c)}$ normalizing the
marked torus (Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§IV.3, p. 518). The input `A.RealizesSelfEquivalences` asks for the first
clause of `EndoscopicEquivalenceStatement` only for comparisons of $A$ to itself.

## Compatible isomorphisms

Under `A.RealizesSelfEquivalences`, `exists_compatible` shows that every
$u\in\operatorname{Aut}(A)$ is induced by an automorphism of the endoscopic group
up to geometric conjugacy. That is, there are $e:H\cong H$ and a geometric point
$y$ with $e(i(a))=y\,i(u(a))\,y^{-1}$ for all $a\in T(\bar F)$
(`A.Compatible A u e`). The proof is by induction on the closure defining
`A.Aut`. A generator is a self-equivalence of the pair, and the statement
provides $e$. The identity uses $e=\mathrm{id}$, $y=1$. For a product $uv$,
let $(e_1,y_1)$ witness compatibility for $u$ and $(e_2,y_2)$ for $v$.
Applying $e_2$ first and then $e_1$ gives $u(v(a))$ on the torus, with
isomorphism $e_1\circ e_2$ and conjugator $e_1(y_2)\,y_1$.
For an inverse take $e^{-1}$ and
$e^{-1}(y)^{-1}$, obtained by applying $e^{-1}$ to the relation at $u^{-1}(a)$.

## Normalizing the central Weyl action

If $u\in\operatorname{Aut}(A)$ fixes $c$ and $r$ lies in
`A.centralWeyl c`, then so does $u\,r\,u^{-1}$ by `conj_mem_centralWeyl`.
Let $z\in I_{i(c)}$ act by $r$,
and let $(e,y)$ be compatible with $u$. Then $y^{-1}e(z)\,y$ acts by
$u\,r\,u^{-1}$, by applying $e$ to $z\,i(a)\,z^{-1}=i(r(a))$ at $a=u^{-1}(b)$.
It lies in the stable centralizer of $i(c)$. By `mem_stableGroup_iso`,
$e(z)\in I_{e(i(c))}$, and $e(i(c))=y\,i(u(c))\,y^{-1}=y\,i(c)\,y^{-1}$. Then
`mem_stableGroup_conj` moves the conjugate to $I_{i(c)}$.

## The subgroup

`discrepancy_eq` writes `A.I.discrepancy A.I w σ` as
$w\,\sigma\,w^{-1}\sigma^{-1}$ in `MulAut A.I.T.Target`, where $\sigma$ acts by
`A.I.T.gal σ`. `fixesSubgroup` is the subgroup of `A.Aut` with carrier
`{w | A.Fixes c w}`. Its subgroup axioms follow from the discrepancy identities.

* The identity fixes $c$, and its discrepancy is trivial.
* For a product, $uv$ fixes $c$, and
  $$
  uv\,\sigma\,(uv)^{-1}\sigma^{-1}
  =u\bigl(v\,\sigma\,v^{-1}\sigma^{-1}\bigr)u^{-1}\cdot u\,\sigma\,u^{-1}\sigma^{-1}.
  $$
  The first factor lies in `centralWeyl c` by `conj_mem_centralWeyl`.
* For an inverse, $u^{-1}$ fixes $c$, and
  $u^{-1}\sigma u\,\sigma^{-1}=u^{-1}\bigl(u\,\sigma\,u^{-1}\sigma^{-1}\bigr)^{-1}u$
  is again handled by `conj_mem_centralWeyl`, applied to $u^{-1}$.

`mem_autAt_iff` concludes that `A.autAt c` equals `fixesSubgroup`, by
`Subgroup.closure_eq`. This holds for every geometric point $c$.
