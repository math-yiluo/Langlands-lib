# Cover times torus on geometric adelic points of a central product in an ambient group

Module `Langlands.Stabilization.TwistedElliptic.WideCentralProductCoverTorus`.

This file states the theorem as the proposition `WideCentralProductCoverTorusStatement` and
does not prove it. It is a form of `WideCoverTorusStatement` (module
`Langlands.Stabilization.TwistedElliptic.WideCoverTorus`) in which the group, the cover and the
torus are all given by their maps into an ambient group scheme `K`. The cover is the simply
connected cover of the derived subgroup of a group `E` that maps into `K`; it need not be
defined in terms of the group whose points are decomposed. That page explains the notation
`GeomAdeles F`, `WidePoints` and `wideMap`, and the source of the decomposition.

## Statement

Let `F` be a number field and `K` a group scheme over `F`. The data are:

- `a : A ⟶ K`, a closed subgroup (`IsClosedSubgroup a`) with `A` connected reductive
  (`IsConnectedReductive A`);
- `m : M ⟶ K`, a closed subgroup with `SubgroupFunctor.range m ≤ SubgroupFunctor.range a`;
- `e : E ⟶ M`, a homomorphism whose underlying morphism of schemes is an open immersion;
- `d : D ⟶ E` and `π : C ⟶ D` with `IsSimplyConnectedDerivedCover d π`. Thus `E` is connected
  reductive, `d` is its derived subgroup and `π` a simply connected cover of `D`;
- `t : T.toGrp ⟶ K`, a closed subgroup (`IsClosedSubgroup t`) with `T` a torus
  (`IsTorus T.toGrp`) and `SubgroupFunctor.range t ≤ SubgroupFunctor.range a`.

There are two further hypotheses.

- **Central product.** Let `y : U ⟶ K.X` be a point of `K` lying in the range of `a`. Then there
  are a flat, surjective, locally finitely presented `p : V ⟶ U`, a point `w` of the center of
  `K` and a point `g : V ⟶ M.X` with `p ≫ y = w * (g ≫ m.hom.hom)`. Both `p ≫ y` and
  `g ≫ m.hom.hom` lie in the range of `a`, so `w` does too. Thus as fppf sheaves inside
  $K$ we have $a(A) = (Z(K) \cap a(A)) \cdot m(M)$.
- **Maximality.** Let `t' : T'.toGrp ⟶ K` be a closed torus with range in the range of `a`, and
  `f : T.toGrp ⟶ T'.toGrp` a homomorphism with `f ≫ t' = t`. Then `f` is an isomorphism. This
  is the condition of `IsMaximalTorus` restricted to tori inside `A`.

The conclusion: every `y : WidePoints K` in the range of `wideMap a` can be written as

```
y = wideMap (π ≫ d ≫ e ≫ m) X * wideMap t s,   X : WidePoints C,  s : WidePoints T.toGrp.
```

In formulas, with $\bar{\mathbb A}_F=\bar F\otimes_F\mathbb A_F$ and $\rho=m\circ e\circ d\circ\pi$:
$a(A(\bar{\mathbb A}_F))\subseteq\rho(C(\bar{\mathbb A}_F))\cdot t(T(\bar{\mathbb A}_F))$ inside
$K(\bar{\mathbb A}_F)$. The reverse inclusion holds as well, since $\rho$ and $t$ land in $A$.

## Origin

Labesse, *Stable twisted trace formula: elliptic terms* (2004), §IV.2, p. 513, notes that the
stabilizer $I^*$ of a twisted element may be disconnected when the group $Z_L$ is
disconnected. He chooses a torus $Z_0$ containing a copy of $Z_L$ and replaces $G^*$ and $I^*$
by the quotients $G_1^*$ and $I_1^*$ of $G^*\times Z_0$ and $I^*\times Z_0$ by $Z_L$. He
observes that $I_1^*$ is the image of $G^*_{\delta^*}\times Z_0$, hence connected. The group
$I_1^*$ is a central product: the image of a possibly disconnected group, times a central
torus. The present statement encodes this shape: `A` is $I_1^*$, `M` is $I^*$, `E` is the
identity component of `M`, and the central points are those of $Z_0$. The decomposition on
$\bar{\mathbb A}_F$-points is the one Labesse uses in §IV.2 (pp. 513–514) to identify the
crossed set of the enlarged group with a complex of tori over $\bar{\mathbb A}_F$.

## Reduction to `WideCoverTorusStatement`

The statement follows from `WideCoverTorusStatement` applied to `A`. This file does not prove
the reduction; the argument is as follows.

1. **Factoring through `A`.** Since `a` is a closed immersion and the ranges of `m` and `t`
   lie in that of `a`, we have `m = m₀ ≫ a` and `t = t₀ ≫ a` with `m₀`, `t₀` closed
   subgroups of `A`. In particular `M` is of finite type.
2. **Central points.** In the central-product hypothesis, `w = (p ≫ y) * (g ≫ m)⁻¹` lies in
   the range of `a`. It is central in `K`, hence its preimage is central in `A`. Hence
   multiplication `Z(A) × M ⟶ A`, `(z, g) ↦ z · m₀(g)`, is an fppf epimorphism, and so is
   `M ⟶ A ⟶ A / Z(A)`.
3. **The identity component.** `E` is connected and `e` is an open immersion, so `e`
   identifies `E` with an open subgroup of `M` contained in `M°`. An open subgroup is closed,
   so `E = M°`. The image of `M°` in the connected group `A / Z(A)` is a closed subgroup of
   finite index, so it is everything. Hence `A = Z(A) · m₀(e(E))` as fppf sheaves.
4. **Derived subgroups.** Commutators of `A` are commutators of points of `m₀(e(E))`, since
   central factors cancel. So the derived subgroup of `A` is the image of the derived
   subgroup `D` of `E`. The map `e ≫ m₀` is an open immersion followed by a closed immersion,
   hence a monomorphism. So `d ≫ e ≫ m₀ : D ⟶ A` is a closed immersion onto the derived
   subgroup of `A`, and `IsSimplyConnectedDerivedCover (d ≫ e ≫ m₀) π` holds.
5. **The torus.** `t₀` is a closed torus of `A`. Since the closed tori of `A` are those of `K`
   inside the range of `a`, the maximality hypothesis says `IsMaximalTorus t₀`.
6. **Conclusion.** `WideCoverTorusStatement` gives, for `y = wideMap a x`,
   `x = wideMap (π ≫ d ≫ e ≫ m₀) X * wideMap t₀ s`. Applying the group homomorphism
   `wideMap a` gives the stated decomposition of `y`.

## Instances

Let `R : TorusResolution i` be a torus resolution of a closed subgroup `i : I ⟶ G` (module
`Langlands.Stabilization.TwistedElliptic.TorusResolution`). Let `P : AdelicPair R` be a
connected central enlargement (module `Langlands.Stabilization.TwistedElliptic.AdelicCosets`).
The module `Langlands.Stabilization.TwistedElliptic.AdelicAbelianization` defines
`P.ambientCover = R.πG ≫ R.dG ≫ P.j` and `P.stableCover = R.lift ≫ P.ambientCover`.

**The enlarged group `P.H`.** Take `K = A = P.H`, `a = 𝟙`, `M = E = G`, `e = 𝟙`, `m = P.j`,
`d = R.dG`, `π = R.πG`, `T = P.T` and `t = P.t`. Then `π ≫ d ≫ e ≫ m` is `P.ambientCover`.
The hypotheses come from the fields of `R` and `P`:

- connected reductivity of `P.H` is `P.reductive`;
- the conditions on `a = 𝟙` and `e = 𝟙`, and the inclusions of ranges in the range of `a`,
  are automatic;
- closedness of `P.j` is `P.closedJ`;
- the cover is `R.coverG`;
- the central-product hypothesis comes from `P.flat`, `P.surjective`, `P.presentation` (the
  multiplication `Z × G ⟶ H` is an fppf cover) and `P.central`;
- the torus hypotheses come from `P.maxT`.

The conclusion is the equation `x = wideMap P.ambientCover X * wideMap P.t t` of
`AdelicPair.Factors`. The plain statement does not apply here, because `R.dG` is the derived
subgroup of `G`, not of `P.H`.

**The enlarged stabilizer `P.A`.** Take `K = P.H`, `A = P.A`, `a = P.a`, `M = I`,
`m = i ≫ P.j`, `E = identityComponent I`, `e = identityComponentι I`, `d = R.dI`,
`π = R.πI`, `T = P.S` and `t = P.s ≫ P.t`. By `R.square`, `π ≫ d ≫ e ≫ m` equals
`P.stableCover`. The hypotheses come from the following.

- `P.connected` and `P.closedA` give connected reductivity and closedness of `A`.
- `R.closed` and `P.closedJ` give closedness of `m`.
- `P.restrict` gives `range m ≤ range a`.
- The instance `isOpenImmersion_identityComponentι` (module
  `Langlands.GroupScheme.IdentityComponent`) makes `e` an open immersion.
- `R.coverI` gives the cover.
- For the central-product hypothesis, write a point of `P.A` fppf-locally as `z · j(g)`, by
  `P.flat`, `P.surjective` and `P.presentation`. The factor `z` is central by `P.central` and
  lies in `P.A` by `P.contains`. So `j(g)` lies in `P.A`, and `g` lies in the range of `i` by
  `P.restrict`.
- `P.torusS`, `P.closedS` with `P.maxT`, and `P.intersection` give the torus hypotheses other
  than maximality.

Maximality of `P.s ≫ P.t` among the closed tori of `P.H` inside `P.A` is not a field of
`AdelicPair`. It holds whenever `P.t` contains a maximal torus of `P.A`. By `P.intersection`,
`P.S` is then a torus of `P.A` containing that maximal torus, so it equals it. With maximality,
the conclusion is the shape of `AdelicPair.Factors.discrepancy_eq`: every point of `P.H` over
$\bar{\mathbb A}_F$ in the range of `wideMap P.a` is
`wideMap P.stableCover k * wideMap (P.s ≫ P.t) s`. The statement is pointwise. It says nothing
about local constancy in the Galois variable, which `AdelicPair.Factors` also requires.

**The group `G`.** The pair `(R.πG ≫ R.dG, R.t)` falls under `WideCoverTorusStatement`
directly, through `R.coverG` and `R.maxT`. Equivalently, it is the instance `K = A = M = E = G`
with `a = m = e = 𝟙` of the present statement.

## References

- J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math. Jussieu 3
  (2004), 473–530: §IV.2, pp. 513–514.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999):
  Proposition 1.6.8 (printed pp. 32–33), through `WideCoverTorusStatement`.
