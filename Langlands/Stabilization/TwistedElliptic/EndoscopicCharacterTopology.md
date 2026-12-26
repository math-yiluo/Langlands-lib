# Formal topological properties of degree-zero abelianized cohomology

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterTopology`.

The module `Langlands.Stabilization.TwistedElliptic.EndoscopicCharacters` gives
the degree-zero groups `D.adelic.H0` and `D.classes.H0` of a three-torus complex `D`
the group topologies coinduced by `D.adelicEdge` and `D.classEdge` from the adelic
points `D.C(𝔸_F)` of the degree-zero torus. For a torus resolution `R` the ambient
group `R.AmbientH0` has the group topology coinduced by `R.ambientEdge` from `R.T(𝔸_F)`.

The proposition `TorusResolution.CharacterProperties` collects topology and duality
conclusions for these groups. See Labesse, *Stable twisted trace formula: elliptic terms*,
IV.1, and *Cohomologie, stabilisation et changement de base*, §1.8.
This module reduces `CharacterProperties` to closedness of the two edge kernels,
closedness of the ambient image and compactness of `E(I,G;𝔸_F/F)`.

The general facts about coinduced group topologies come from
`Langlands.Stabilization.TwistedElliptic.CoinducedGroupTopology`.

## A general duality lemma

`exists_pontryaginDual_quotient`. Let `A` be a locally compact commutative topological
group, `H` a subgroup, and `K` a subgroup of the Pontryagin dual of `A` whose members are
exactly the characters trivial on `H`. Then there is an isomorphism of topological groups
`e : PontryaginDual (A ⧸ H) ≃ₜ* K` with `(e χ) x = χ (x mod H)`.

*Proof.* The forward map composes with the continuous quotient homomorphism `A → A ⧸ H`. It
is continuous by `ContinuousMonoidHom.continuous_comp_left`. The inverse map sends
`ψ ∈ K` to the character of `A ⧸ H` induced by `ψ` (`QuotientGroup.lift`), which is
continuous because `A → A ⧸ H` is a quotient map. For continuity of the inverse, by
`ContinuousMonoidHom.continuous_of_continuous_uncurry` it suffices that
`(ψ, q) ↦ ψ̄ q` is continuous on `K × (A ⧸ H)`. Since `id × (A → A ⧸ H)` is an open
quotient map, this is equivalent to continuity of evaluation `(ψ, a) ↦ ψ a` on `K × A`.
Evaluation is continuous because `A` is locally compact
(`ContinuousMonoidHom.instContinuousEval`).

## Adelic points of tori

Let `T` be a torus over `F`. Then `T` is affine (`SplittingAssembly.isAffine_of_isTorus`) and
smooth (`IsTorus.smooth`), hence locally of finite type. So `Adelic.isTopologicalGroup_points`
and `Adelic.locallyCompactSpace_points` follow from the Library instances for
`Global.AdelicGroupPoints F T`. Those are the same points with the same topology as
`Points T 𝔸[F]`.

## Edge maps

`CoeffComplex.Map.onH0_edge`: a cochain map `φ` sends the edge class of `j x` to the edge
class of `φ.c (j x)`. Both are classes of total cocycles `(1, 1, -)`, and `φ` fixes the
trivial components.

## Three-torus complexes

For a three-torus complex `D`, the adelic points `D.C(𝔸_F)` of the degree-zero
torus form a locally compact topological group. The following results apply
`CoinducedGroupTopology` to the edge maps.

- `isOpenMap_adelicEdge` and `isOpenMap_classEdge` prove that both edge maps are open.
- `continuous_adelicEdge` and `continuous_classEdge` prove that both are continuous.
- `continuous_projection_onH0` proves continuity of `D.projection.onH0`. By definition
  `D.classEdge = D.projection.onH0 ∘ D.adelicEdge`, which is continuous, so this follows
  from `continuous_of_continuous_comp`.
- `locallyCompactSpace_adelic` and `locallyCompactSpace_classes` give local compactness.
- By `t2Space_adelic_iff` and `t2Space_classes_iff`, each group is Hausdorff if and only if the
  kernel of its edge map is closed in `D.C(𝔸_F)`.

## Torus resolutions

Let `R` be a torus resolution.
- By `ambientToClasses_ambientEdge`, `R.ambientToClasses (R.ambientEdge x)` equals
  `R.tori.classEdge (v x)`, where `v : R.T(𝔸_F) → R.V(𝔸_F)` is induced by `R.v`. The map
  `R.fromAmbient` is `v` in degree zero, and `v` commutes with the extension of scalars from
  `𝔸_F` to `F̄ ⊗ 𝔸_F`. So the identity holds by definitional unfolding.
- `continuous_ambientToClasses` proves continuity of `R.ambientToClasses`. Its composite with
  `R.ambientEdge` is `R.tori.classEdge ∘ v`, which is continuous
  (`GroupScheme.continuous_affinePointsTarget`). Since `R.AmbientH0` carries the topology
  coinduced by `R.ambientEdge`, `continuous_of_continuous_comp` applies.
- `exists_pontryaginDual_E` proves the last clause of `CharacterProperties`. It gives
  `e : PontryaginDual R.E ≃ₜ* R.K₁` with `(e χ) x = χ (x mod image)`. This is
  `exists_pontryaginDual_quotient` for `A = R.ClassH0`, which is locally compact, and the
  ambient image `H`. A character is trivial on `H` exactly when it lies in `R.K₁`.
- `characterProperties_of` combines these results to prove `R.CharacterProperties` when
  the two edge kernels and the image of `R.ambientToClasses` are closed and `R.E` is compact.
