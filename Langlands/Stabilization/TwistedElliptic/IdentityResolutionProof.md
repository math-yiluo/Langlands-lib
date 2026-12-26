# A torus resolution of the identity

`identityResolution` proves `IdentityResolutionStatement` from
`ConnectedTamagawaSteps`. For every connected reductive group \(G\) over a
number field it constructs an element of `TorusResolution (𝟙 G)`. This is the
identity case of the square of tori in Labesse, *Stable twisted trace formula*
(2004), IV.1, pp. 509–510. In this case the subgroup \(S\) in the square
equals the ambient maximal torus \(T\).

## The cover and the tori

`AlgebraicFundamentalGroup.nonempty_choice` supplies a maximal torus
\(T\hookrightarrow G\) and a simply connected cover \(C\to D\) of the
derived subgroup \(D\hookrightarrow G\). The source of the resolution
uses the derived subgroup of \(G^\circ\). Since \(G\) is connected, applying
`IdentityComponent.isoOfIsOpenImmersion` to its identity gives an
isomorphism \(e:G\to G^\circ\) whose composite with the inclusion is the
identity. Compose \(D\hookrightarrow G\) with \(e\).
`IsDerivedSubgroup.comp_iso_via_comap` identifies the resulting map as a
derived subgroup. The covering map stays the same, so the identity of \(C\)
serves as the lift in the commutative square.

Take both \(S_{\mathrm{sc}}\) and \(T_{\mathrm{sc}}\) to be the pullback
\(C\times_G T\). `Choice.scInclusion_isMaximalTorus` gives maximality in
\(C\), and `range_subgroupIntersectionFst_eq_comap` gives the exact
inverse image as a subgroup functor. Use the identity between these two
copies and the second projection to \(T\). The required relation with the
covering map is the pullback equation.

## The centralizers and the quotient

`toralCentralizer_id_eq` computes \(S\). Intersecting with the range of
the identity leaves the centralizer of the image of \(S_{\mathrm{sc}}\)
in \(G\). By `AlgebraicFundamentalGroup.torusCentralizer_scInclusion_eq`
this equals the centralizer of \(T\), which is \(T\) itself by
`maximalTorusCentralizer`. The latter theorem again gives
\(Z_G(S)=T\). These are equalities of subgroup functors, so they apply
over arbitrary test schemes.

For \(V=T/S\) use `trivialCommGroupScheme`, a split torus of rank zero.
`quotient_by_whole_torus` verifies `RelativeRoot.IsFppfQuotient` for the
unique map to it. The underlying map is the structure morphism of \(T\).
It is flat and locally of finite presentation by smoothness and surjective
by the unit section. On each test scheme all points map to the identity,
so the kernel equals the inverse image in \(T\) of the range of \(T\).
Uniqueness of points of \(V\) also gives the last complex equation.
