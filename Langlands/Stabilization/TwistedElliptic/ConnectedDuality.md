# Dual-centre coordinates on an arbitrary inner form

Let $G,H$ be connected reductive groups over a field $F$, with an
isomorphism $e$ over an algebraic closure. Suppose that for each Galois
element $\sigma$ there is a geometric point $u_\sigma$ of $H$ such that
$$
 e(\sigma x)=u_\sigma\,\sigma(e(x))\,u_\sigma^{-1}
$$
for all geometric points $x$ of $G$. The groups may both be non-quasi-split.

`isInnerGeometric_of_descent` derives the hypothesis of the comparison of
fundamental groups in `Singular.InnerFundamental`. Choose the points
$u_\sigma$ and pass to sections of the base-changed group schemes using
`PinnedTwist.group_descent_on_points`. Solve the displayed identity for
$\sigma(e(x))$. The conjugator on the target is $u_\sigma^{-1}$.
`descentConjugate_eq_comp_innerIso` promotes this equality on sections to
one on scheme morphisms. No cocycle condition on the chosen points is used.

Now let $F$ be a number field and $a$ any choice of maximal torus and cover
for $H$. The following are consequences of `AmbientTate`, `ShaOrder`,
`ConnectedTamagawaProof` and `InnerCocenterOrder`.

* `TorusResolution.ambientTateOfDescent` gives, on any torus resolution with
  ambient group $G$, a multiplicative equivalence from the degree-one
  ambient adelic class group to the torsion of the Galois coinvariants of
  the lattice quotient at $a$. It applies `TorusResolution.ambientTate` to
  the scheme-theoretic conjugacy just established.
* `centreDuality_of_innerDescent` gives `CentreDuality` in the coordinates
  of $a$. It applies `centreDuality_iff_shaOrder` with `connectedTamagawa`
  and `shaOrder_of_connectedReductive`. Thus one has both an ambient
  comparison on an identity resolution and the existence of a bijection
  from the adelically trivial classes of $G$ to the complex characters of
  the degree-one localization kernel for the dual centre of $H$. The
  latter follows from finite cardinalities and carries no assertion of
  canonicity or functoriality.
