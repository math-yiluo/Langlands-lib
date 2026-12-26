# Proof that the adelic stabilizer in the inner model is closed

This module proves `InnerStabilizerClosedStatement` (module
`Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosed`) as the
theorem `innerStabilizerClosed`.

Notation: \(G_1\) is `Y.B`, \(G_1^*\) is `P.H`, \(i:I_1^*\to G_1^*\) is
`P.i`, \(\psi_1\) is `Y.e`, \(\overline F\) is the algebraic closure,
\(\mathbb A=\mathbb A_F\) the adele ring, and \(X=G_1(\mathbb A)\) with its
evaluation topology.

## Auxiliary results

* `isClosed_setOf_tensorMap_eq_zero`. Let \(F\) be a field, \(K,T,A\)
  commutative \(F\)-algebras with \(A\) a \(T_1\) space, and
  \(\mathrm{ev}_g:T\to A\) a family of \(F\)-algebra maps indexed by a
  topological space \(X\) such that \(g\mapsto\mathrm{ev}_g(m)\) is
  continuous for every \(m\in T\). Then for each \(t\in K\otimes_F T\) the set
  \(\{g : (\mathrm{id}\otimes\mathrm{ev}_g)(t)=0\}\) is closed. Proof: for a
  basis \(b\) of \(K\) over \(F\), the isomorphism
  `TensorProduct.equivFinsuppOfBasisLeft` sends \(K\otimes_F T\) to finitely
  supported families in \(T\), compatibly with \(\mathrm{id}\otimes
  \mathrm{ev}_g\) (checked on pure tensors). So the set is
  \(\bigcap_i\{g:\mathrm{ev}_g(t_i)=0\}\), an intersection of preimages of the
  closed point \(0\).
* `mem_range_affinePointsTarget_iff`. For a closed immersion \(f:G\to H\) of
  affine group schemes over \(F\) and any coefficient algebra \(A\), a point
  \(y\in H(A)\) lies in the image of \(G(A)\) if and only if every global
  function in the kernel of \(f^*:\Gamma(H)\to\Gamma(G)\) vanishes at \(y\).
  The forward direction is `affinePointEvaluation_postcomp`. For the converse,
  \(f^*\) is surjective (`IsClosedImmersion.isAffine_surjective_of_isAffine`),
  so the algebra map \(\Gamma(H)\to A\) of \(y\) factors through \(f^*\)
  (`AlgHom.liftOfSurjective`). The factorization gives a point of \(G\) whose
  image is \(y\), by `affineSchemePointEquiv_natural`.
* `universalAlg`, `universalPoint`. Let \(T=C(X,\mathbb A)\). The map
  \(a\mapsto(g\mapsto a(g))\) is an \(F\)-algebra map
  \(\Gamma(G_1)\to T\), since evaluation of global functions is continuous on
  \(X\). Through `affineSchemePointEquiv` it defines a point
  \(u\in G_1(T)\) (`universalPoint`). `universalPoint_specialize` shows that
  pushing \(u\) along evaluation at \(g\) gives back \(g\); both sides have the
  same values on all global functions (`affinePointEvaluation_injective`).
* `wideGen`. This is the map \(G_1(S)\to G_1^*(S)\) induced by \(\psi_1\), for
  any \(\overline F\)-algebra \(S\). It is built exactly as `Inner.wide`, so
  `wide_eq_wideGen` holds by definition. `wideGen_natural` states that it
  commutes with every \(\overline F\)-algebra map \(S\to S'\). The proof uses
  `Lie.affineBaseChangeEquiv_naturality` and associativity of composition.

## Proof of the theorem

The groups \(G_1\), \(G_1^*\) and \(I_1^*\) are affine because they are
connected reductive (`isAffine_of_isAffineHom`), and \(i\) is a closed
immersion (`P.closedI`). The adele ring is Hausdorff.

Let \(c:\mathbb A\to T\) be the inclusion of constants. For \(g\in X\) let
\(\sigma_g=\mathrm{id}\otimes\mathrm{ev}_g:\overline F\otimes_F T\to
\overline F\otimes_F\mathbb A\). Push \(x\) along \(\mathrm{id}\otimes c\) to
\(x'\). Define
\[
  Z = x'\cdot\mathrm{wideGen}\bigl(\text{image of } u \text{ in }
  G_1(\overline F\otimes_F T)\bigr)\cdot x'^{-1}
  \in G_1^*(\overline F\otimes_F T).
\]
Since \(\sigma_g\circ(\mathrm{id}\otimes c)=\mathrm{id}\), and \(\sigma_g\)
composed with the inclusion of \(T\) is the inclusion of \(\mathbb A\)
composed with \(\mathrm{ev}_g\), naturality and `universalPoint_specialize`
give
\[
  \sigma_g(Z) = x\,\psi_1(g)\,x^{-1}\qquad(g\in X).
\]
By `mem_range_affinePointsTarget_iff` and `affinePointEvaluation_map`, \(g\)
lies in `Y.stabilizer x` exactly when \(\sigma_g(Z^*a)=0\) for every \(a\) in
the kernel of \(i^*\). Hence
\[
  \texttt{Y.stabilizer x}=\bigcap_{a\in\ker i^*}
    \{\,g\in X : \sigma_g(Z^*a)=0\,\},
\]
and each set on the right is closed by `isClosed_setOf_tensorMap_eq_zero`,
applied with \(K=\overline F\) and \(\mathrm{ev}_g\) the evaluation of
continuous functions at \(g\).
