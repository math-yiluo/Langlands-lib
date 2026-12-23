# The cochains of a quasi-split twisted inner form

This module supplies the existence half of
`Langlands.Stabilization.TwistedElliptic.TwistedInnerFormStatement`
(module `Langlands.Stabilization.TwistedElliptic.InnerForm`), following
Labesse, *Stable twisted trace formula: elliptic terms* (2004), §III.2,
Lemma III.2.1, except for the choice of the twisting automorphism of the
quasi-split group and of the chart origin, which enter
`nonempty_twistedInnerForm_of_pinned` as hypotheses. All declarations are in
the namespace `Langlands.Stabilization.TwistedElliptic.InnerFormCochain`. The
module adds no axioms; its auxiliary definitions are `zeta`, `embPoint`,
`closureIso` and `liftCochain`, described below.

Notation: \(\Gamma=\operatorname{Gal}(\bar F/F)\); for a geometric
isomorphism `e`, \(E\) is `geomIso e`; \(\theta^\natural\) and \(\psi^\natural\)
are `geomAut θ` and `geomAut ψ`.

## Group theory (section `Algebra`)

Here \(\Gamma\) acts by `MulDistribMulAction` on groups \(A\) and \(B\),
\(E:A\simeq B\), \(\Theta\in\operatorname{Aut}A\),
\(P\in\operatorname{Aut}B\) commute with the action, \(u:\Gamma\to B\),
\(r\in B\), and the hypotheses are

- `hE`: \(E(\sigma g)=u_\sigma\,\sigma(E g)\,u_\sigma^{-1}\),
- `hc`: \(E(\Theta g)=r\,P(E g)\,r^{-1}\).

Results:

- `commute_of_conj_eq`: if \(a\) and \(b\) induce the same inner automorphism,
  then \(ab^{-1}\) is central.
- `defect_commute`: the coboundary
  \(\partial u_{\sigma,\tau}=u_\sigma\,\sigma(u_\tau)\,u_{\sigma\tau}^{-1}\) is
  central. Indeed, applying `hE` to \(\sigma\tau\) and to \(\sigma\) after
  \(\tau\) shows that \(u_{\sigma\tau}\) and \(u_\sigma\sigma(u_\tau)\) induce the
  same inner automorphism of \(B\) (every element of \(B\) is
  \((\sigma\tau)E(g)\)).
- `zeta` is \(z_\sigma=u_\sigma\,\sigma(r)\,P(u_\sigma)^{-1}\,r^{-1}\).
- `zeta_commute`: \(z_\sigma\) is central. Transporting `hc` by \(\sigma\) and
  comparing with `hE` shows that \(u_\sigma\sigma(r)\) and \(r P(u_\sigma)\)
  induce the same inner automorphism.
- `zeta_defect`: \(z_\sigma\,\sigma(z_\tau)\,z_{\sigma\tau}^{-1}
  =\partial u_{\sigma,\tau}\,P(\partial u_{\sigma,\tau})^{-1}\), a computation in
  \(B\) using the centrality of \(z\) and of \(\partial u\).
- `zeta_descent`: \(E(\sigma p)\,r=z_\sigma^{-1}\,(u_\sigma^{-1})^{-1}\,
  \sigma(E(p)\,r)\,P(u_\sigma^{-1})\), from `hE` and the centrality of
  \(z_\sigma\). Its right side is the right side of the field `space_descent`
  of `TwistedInnerForm` once the conjugation of `TwistedSpace.ofAut` is unfolded.

## Galois continuity and centrality

- `isLocallyConstant_of_fixing`: a function on \(\Gamma\) that is invariant under
  right multiplication by the fixing subgroup of a finite subextension is
  locally constant (that subgroup is open).
- `isLocallyConstant_smul`: for `G` with affine total space, locally of finite
  type, and a geometric point \(g\), \(\sigma\mapsto\sigma g\) is locally constant:
  the coordinates of \(g\) generate a finite subextension
  (`IdentityComponent.exists_finite_fixing_algHoms`), and its fixing subgroup
  fixes \(g\) (`GaloisPoint.coordinates_conjugate`).
- `isCentralPoint_of_commute`: for connected reductive `H`, a geometric point
  commuting with every geometric point lies in the scheme centre
  (`IsCentralPoint`). Over \(\bar F\) the base change is connected reductive
  (`connectedReductiveFieldExtensionStatement`), and its central rational
  points are scheme-central by
  `RationalCenterComparisonProof.center_le_schemeCenterPoints`;
  `center_baseChange` returns to the centre of `H`.

## The quasi-split inner form and its cochain

`quasiSplitInnerFormExistence` gives, for connected reductive `G`, a
`QuasiSplitInnerForm G`: a quasi-split model \(H\), a finite Galois splitting
field \(K\) (`carrier`), a local isomorphism from \(H\) to \(G\) over
\(\operatorname{Spec}K\), an adjoint quotient of \(H\) and an adjoint-valued
cocycle with the discrepancy equation.

- `embPoint φ` is the geometric point of \(\operatorname{Spec}K\) given by an
  \(F\)-embedding \(\varphi:K\to\bar F\); `ringTestMap_comp_embPoint` says that
  composing with \(\sigma\) gives `embPoint (σ ∘ φ)`.
- `closureIso j` is the base change to \(\bar F\) of the local isomorphism,
  refined along `embPoint j` (`LocalGroupIso.refine`, `toBaseChangeIso`);
  `geomIso_toBaseChangeIso` and `geomIso_closureIso` compute it on
  coefficient points.
- `exists_lift`: every \(\bar F\)-point of the adjoint quotient lifts to \(H\),
  because the quotient is surjective and locally of finite presentation and
  \(\bar F\) is algebraically closed
  (`exists_point_lift_of_locallyOfFiniteType_surjective`).
- `liftCochain j φ` is a chosen lift of the adjoint cocycle at the pair
  `embPoint j`, `embPoint φ`, and `comp_localIso` combines the naturality of the
  local isomorphism with the discrepancy equation and
  `IsAdjointQuotient.innerAction_act_lift`: the Galois conjugate of the image of
  \(h\) is the image of \(\sigma h\) conjugated by
  `liftCochain j (σ ∘ j)`.
- `exists_closure_cochain`: for connected reductive `G` there are a quasi-split
  \(H\), an isomorphism `e : overClosure G ≅ overClosure H` and a locally
  constant \(u:\Gamma\to H(\bar F)\) with
  \(E(\sigma g)=u_\sigma\,\sigma(E g)\,u_\sigma^{-1}\). Take
  \(e\) = `(closureIso j).symm` for \(j\) = `IsAlgClosed.lift` and
  \(u_\sigma\) = `liftCochain j (σ ∘ j)`. It depends on \(\sigma\) only through
  \(\sigma\circ j\), which is constant on cosets of the fixing subgroup of a
  finite subextension containing \(j(K)\); this gives local constancy.

## Assembly

- `geomIso_compatible`: from
  `b.mapIso θ ≪≫ e = e ≪≫ b.mapIso ψ ≪≫ innerIso r` one gets
  \(E(\theta^\natural g)=r\,\psi^\natural(E g)\,r^{-1}\), by `geomIso_trans` and
  `geomIso_innerIso`.
- `nonempty_twistedInnerForm_of_pinned`: given quasi-split `H`, `θ`, `e`, a
  locally constant \(u\) satisfying the group descent equation, `ψ : H ≅ H`
  whose base change underlies a self-isomorphism of a Galois-compatible pinning
  (the field `preservesSplitting` of `QuasiSplitChart`), and \(r\) with the
  compatibility above, there is a
  `TwistedInnerForm θ ⟨H, hH, ψ, hψ⟩`. Its fields are `groupIso := e`,
  `origin := r`, `compatible`, `u`, and `z := zeta`. The section `Algebra` is
  applied with \(E\) = `geomIso e`, \(\Theta=\theta^\natural\),
  \(P=\psi^\natural\) (these commute with \(\Gamma\) by `smul_geomAut`). Then
  `z_central` and `defect_central` follow from `zeta_commute`,
  `defect_commute` and `isCentralPoint_of_commute`, `defect_eq` is
  `zeta_defect`, and `space_descent` is `zeta_descent`. Local constancy of
  \(z\) comes from that of \(u\), of \(\sigma\mapsto\sigma r\)
  (`isLocallyConstant_smul`) and of constants, combined with
  `IsLocallyConstant.comp` and `IsLocallyConstant.comp₂`.
