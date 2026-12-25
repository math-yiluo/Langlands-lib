# Discreteness of the adelic coefficient actions

`Langlands.Stabilization.TwistedElliptic.adelicCoefficient` proves
`AdelicCoefficientStatement` from
[AdelicCohomology](AdelicCohomology.md). Let \(F\) be a number field,
\(\Gamma=\operatorname{Gal}(\bar F/F)\) with the Krull topology and
\(\overline{\mathbb A}_F=\bar F\otimes_F\mathbb A_F\), on which
\(\sigma\in\Gamma\) acts by \(\sigma\otimes 1\) (`Adelic.sigma`). The
statement asserts that for every term \(M\) of the complexes
`ThreeTori.adelic`, `ThreeTori.classes` and `TorusResolution.ambient`,
and every \(m\in M\), the orbit map \(\sigma\mapsto\sigma(m)\) is locally
constant on \(\Gamma\). This is the discreteness used in Labesse,
*Cohomologie, stabilisation et changement de base* (1999), §1.4,
pp. 24–27, where \(\overline{\mathbb A}_F\) is the inductive limit of
\(\mathbb A_F\otimes_F K\) over the finite extensions \(K\subset\bar F\)
and cohomology with coefficients in its points is the inductive limit of
the cohomology of the finite quotients \(\operatorname{Gal}(K/F)\).

## Open stabilizers give locally constant orbits

`AdelicCoefficient.isLocallyConstant_orbit` is a statement about any
topological group \(\Gamma\) acting through a homomorphism
\(\alpha:\Gamma\to\operatorname{End}(X)\). If an open set \(H\ni 1\)
fixes \(x\), then for every \(\sigma_0\) the elements \(\tau\) with
\(\sigma_0^{-1}\tau\in H\) form a neighbourhood of \(\sigma_0\), by
continuity of left translation, and for them
\[
 \alpha(\tau)x=\alpha(\sigma_0)\,\alpha(\sigma_0^{-1}\tau)x=\alpha(\sigma_0)x .
\]
So the orbit map is eventually equal to its value near every point,
which is local constancy (`IsLocallyConstant.iff_eventually_eq`).

## Points of a torus over the geometric adeles

`AdelicCoefficient.exists_finset_sigma` shows that every
\(y\in\bar F\otimes_F\mathbb A_F\) is fixed by every \(\sigma\) fixing a
suitable finite set \(S_y\subset\bar F\). The proof is induction on
tensors: for \(a\otimes b\) take \(S=\{a\}\), and for a sum take the
union of the two sets.

`AdelicCoefficient.coordinateAlgebra_finiteType` shows that for an affine
group scheme \(T\) over \(F\) whose structure morphism is locally of finite
type, the chosen coordinate algebra `Lie.coordinateAlgebra T` is a finitely
generated \(F\)-algebra. The isomorphism `Lie.coordinateIso T` over
\(\operatorname{Spec}F\) identifies the structure morphism of \(T\) with
\(\operatorname{Spec}\) of the algebra map, and
`HasRingHomProperty.Spec_iff` for `LocallyOfFiniteType` turns this into
finite type of the algebra map.

`AdelicCoefficient.exists_open_fix` combines the two. A point
\(x\in T(\overline{\mathbb A}_F)\) corresponds under
`Lie.pointCoordinates` to an \(F\)-algebra map
\(\varphi:\mathcal O(T)\to\overline{\mathbb A}_F\). Choose finitely many
generators \(g_1,\dots,g_n\) of \(\mathcal O(T)\), let \(U\) be the union
of the finite sets \(S_{\varphi(g_i)}\) and let \(E=F(U)\). Since \(U\) is
finite and algebraic over \(F\), \(E\) is finite-dimensional, so its fixing
subgroup is open in the Krull topology
(`IntermediateField.fixingSubgroup_isOpen`). For \(\sigma\) in this
subgroup, `Lie.pointCoordinates_naturality` identifies the coordinates of
\(\sigma(x)\) with \((\sigma\otimes1)\circ\varphi\). This agrees with
\(\varphi\) on every generator, hence everywhere
(`AlgHom.ext_of_adjoin_eq_top`), and injectivity of `Lie.pointCoordinates`
gives \(\sigma(x)=x\).

For a torus over \(F\), in the sense of `IsTorus`,
`SplittingAssembly.isAffine_of_isTorus` gives an affine total space, hence
an affine structure morphism over the affine base, and `IsTorus.smooth`
gives smoothness, hence local finite type. Therefore:

- `AdelicCoefficient.isLocallyConstant_points`: the orbit maps on
  \(T(\overline{\mathbb A}_F)\) are locally constant;
- `AdelicCoefficient.isLocallyConstant_classes`: the orbit maps on the
  adelic classes \(T(\overline{\mathbb A}_F)/T(\bar F)\) are locally
  constant. A class is the image of some \(x\), the induced action
  satisfies \(\sigma(\bar x)=\overline{\sigma(x)}\), and the open subgroup
  fixing \(x\) also fixes \(\bar x\).

## The three complexes

`adelicCoefficient` applies these lemmas term by term. In
`ThreeTori.adelic` and `ThreeTori.classes` the three terms are the
geometric adelic points, respectively adelic classes, of the tori
`D.A`, `D.B`, `D.C`, which are tori by the fields `torusA`, `torusB`,
`torusC`. In `TorusResolution.ambient` the first term is the one-point
group, on which every function is constant, and the other two terms are
the geometric adelic points of `R.Tsc` and `R.T`, which are tori by the
first components of `maxTsc` and `maxT`.
