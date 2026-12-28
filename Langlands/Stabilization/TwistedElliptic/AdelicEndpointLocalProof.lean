import Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimple
import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparisonProof
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof

/-! # Local comparison of the neutral centralizers of adelic endpoints -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer Global GaloisPointComparison Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace OrbitalSign

section Quotient

variable {F : Type u} [Field F] [NumberField F]
  {G I H A : GroupScheme (Spec (CommRingCat.of F))}

open Global.GeometricLocalTensor in
/-- An adelic point lifts at almost every place, with a single adele supplying the lifts. -/
private theorem lift_cofinite {X Y : Over (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [_root_.AlgebraicGeometry.IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    (q : X ⟶ Y) [Smooth q.left] [Surjective q.left] [GeometricallyConnected q.left]
    (a : ringTest F 𝔸[F] ⟶ X) (d : ringTest F 𝔸[F] ⟶ Y) :
    ∃ z : ringTest F 𝔸[F] ⟶ X, ∀ᶠ v : Global.FinitePlace F in cofinite,
      ringTestMap F (adeleProjection F (.inr v)) ≫ z ≫ q =
        ringTestMap F (adeleProjection F (.inr v)) ≫ d := by
  obtain ⟨S, M, _, _, _, ⟨e⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ X
  obtain ⟨T, N, _, _, _, ⟨f⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ Y
  let := numberFieldSpreadAdelePointTopology F S.val M X e
  let := numberFieldSpreadAdelePointTopology F T.val N Y f
  have ho := (adelicSpreadSmoothOpen.2 F S.val T.val M N X Y e f q).isOpen_range
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_eventually_eq_of_open F T.val N Y f _ ho
    ⟨_, a, rfl⟩ d
  have hinj : Function.Injective (Sum.inr : Global.FinitePlace F → Place F) :=
    fun _ _ h => Sum.inr.inj h
  exact ⟨p, hinj.tendsto_cofinite.eventually hp⟩

/-- Descent of a map constant on the left cosets only needs one fppf representative. -/
private theorem descend_quotient {i : I ⟶ G} {Y : Over (Spec (CommRingCat.of F))}
    (c : AdelicCoset i) (r : G.X ⟶ Y)
    (hr : ∀ (U : Over (Spec (CommRingCat.of F))) (x y : U ⟶ G.X),
      x * y⁻¹ ∈ (SubgroupFunctor.range i).carrier U → x ≫ r = y ≫ r)
    {V : Over (Spec (CommRingCat.of F))} (v : V ⟶ adelicSpec F) [EffectiveEpi v.left]
    (y : V ⟶ G.X) (hy : y ∈ c.sections V v) :
    ∃ d : adelicSpec F ⟶ Y, v ≫ d = y ≫ r := by
  apply over_desc
  intro Z a b hab
  let W : Over (Spec (CommRingCat.of F)) := Over.mk (a ≫ V.hom)
  let a' : W ⟶ V := Over.homMk a rfl
  have hw : b ≫ V.hom = a ≫ V.hom := by
    rw [← Over.w v, ← Category.assoc, ← hab, Category.assoc]
  let b' : W ⟶ V := Over.homMk b hw
  have e : a' ≫ v = b' ≫ v := Over.OverMorphism.ext hab
  have ha := c.pull v a' y hy
  rw [e] at ha
  have h := hr W (a' ≫ y) (b' ≫ y) ((c.coset _ _ _ (c.pull v b' y hy)).mp ha)
  rw [Category.assoc, Category.assoc] at h
  exact congrArg CommaMorphism.left h

set_option maxHeartbeats 1400000 in
/-- A homomorphism carrying the stabilizer into a connected subgroup gives local
representatives modulo that subgroup at almost every place. -/
private theorem cofinite_representatives {i : I ⟶ G} (c : AdelicCoset i)
    (hH : IsConnectedReductive H) (j : G ⟶ H)
    [Smooth A.X.hom] [IsAffineHom A.X.hom] [ConnectedSpace A.X.left]
    (b : A ⟶ H) (hb : IsClosedSubgroup b)
    (hle : SubgroupFunctor.range i ≤ (SubgroupFunctor.range b).comap j)
    {V : Over (Spec (CommRingCat.of F))} (v : V ⟶ adelicSpec F) [EffectiveEpi v.left]
    (y : V ⟶ G.X) (hy : y ∈ c.sections V v) :
    ∃ x : adelicSpec F ⟶ H.X, ∀ᶠ w : Global.FinitePlace F in cofinite,
      ∀ (U : Over (Spec (CommRingCat.of F))) (a : U ⟶ ringTest F (FiniteCompletion F w))
        (l : U ⟶ V), a ≫ ringTestMap F (adeleProjection F (.inr w)) = l ≫ v →
        (l ≫ v ≫ x) * (l ≫ y ≫ j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range b).carrier U := by
  have := hH.smooth
  have := hH.isAffineHom
  have : GeometricallyConnected A.X.hom := A.geometricallyConnected_of_connected
  obtain ⟨Y, p, hsep, hft, hqc, hsm, hs, _, hp⟩ :=
    smoothSubgroupQuotientExistence F H A b hb inferInstance
  have hconn : GeometricallyConnected p.left := by
    have : Mono b.hom.hom := hb.mono_overHom
    have hpb := (QuotientCell.multiplication_isPullback b (𝟙 H.X) p hp).map
      (Over.forget (Spec (CommRingCat.of F)))
    change IsPullback (QuotientCell.multiplication b (𝟙 H.X)).left
      (fst H.X A.X).left p.left ((𝟙 _) ≫ p).left at hpb
    simp only [Category.id_comp] at hpb
    have hfst : GeometricallyConnected (fst H.X A.X).left := by
      change GeometricallyConnected (pullback.fst H.X.hom A.X.hom)
      infer_instance
    have : MorphismProperty.DescendsAlong
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
      GeometricallyConnected.descendsAlong_surjective
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) hpb.flip hs hfst
  let r := (j.hom.hom)⁻¹ ≫ p
  have hr : ∀ (U : Over (Spec (CommRingCat.of F))) (x z : U ⟶ G.X),
      x * z⁻¹ ∈ (SubgroupFunctor.range i).carrier U → x ≫ r = z ≫ r := by
    intro U x z hx
    have h : (x * z⁻¹) ≫ j.hom.hom ∈ (SubgroupFunctor.range b).carrier U := hle U hx
    rw [MonObj.mul_comp, GrpObj.inv_comp] at h
    unfold r
    rw [← Category.assoc, ← Category.assoc z,
      GrpObj.comp_inv, GrpObj.comp_inv, hp, inv_inv]
    exact h
  obtain ⟨d, hd⟩ := descend_quotient c r hr v y hy
  obtain ⟨x, hx⟩ := lift_cofinite p 1 d
  let z : adelicSpec F ⟶ H.X := x
  refine ⟨z⁻¹, ?_⟩
  filter_upwards [hx] with w hw
  intro U a l e
  let π : ringTest F (FiniteCompletion F w) ⟶ adelicSpec F :=
    ringTestMap F (adeleProjection F (.inr w))
  change a ≫ π = l ≫ v at e
  have he : (l ≫ v) ≫ z ≫ p = (l ≫ v) ≫ d := by
    rw [← e, Category.assoc, Category.assoc a _ d]
    exact congrArg (a ≫ ·) hw
  rw [← Category.assoc l v, GrpObj.comp_inv, ← hp, Category.assoc, he,
    Category.assoc, hd]
  unfold r
  simp only [← Category.assoc, GrpObj.comp_inv]

end Quotient

section Enlargement

variable {k : Type u} [Field k] {G H B : GroupScheme (Spec (CommRingCat.of k))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} (X : CentralTorusQuotient hG θ)

/-- In the central enlargement the image of the original group is normal. -/
private theorem normal_image : (SubgroupFunctor.range X.j).IsNormal := by
  intro U x y _ hy
  obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  obtain ⟨V, a, w, hf, hs, hl, hw⟩ := AdelicPair.pull_cover x
    (subgroupMultiplication X.z X.j) inferInstance inferInstance inferInstance
  let z := (w ≫ fst X.Z.toGrp.X G.X) ≫ X.z.hom.hom
  let t := w ≫ snd X.Z.toGrp.X G.X
  have he : a ≫ x = z * (t ≫ X.j.hom.hom) := by
    rw [hw, subgroupMultiplication, MonObj.comp_mul, ← Category.assoc, ← Category.assoc w (snd _ _)]
  apply SubgroupFunctor.mem_range_of_comp_mem_range X.j a
  refine SubgroupFunctor.mem_range.mpr ⟨t * (a ≫ g) * t⁻¹, ?_⟩
  have hz : z ∈ (center X.H).carrier V := X.central V ⟨w ≫ fst _ _, rfl⟩
  have hc := (commute_of_mem_center hz
    ((t ≫ X.j.hom.hom) * ((a ≫ g) ≫ X.j.hom.hom) * (t ≫ X.j.hom.hom)⁻¹)).eq
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, he, ← Category.assoc a g, mul_inv_rev]
  symm
  rw [mul_assoc z, mul_assoc z, ← mul_assoc (_ * _) _ z⁻¹, ← mul_assoc z, hc,
    mul_inv_cancel_right]

private theorem adjoint_map {φ : H ≅ H} {j : G ⟶ H} (hj : j ≫ φ.hom = θ.hom ≫ j)
    (p : rationalPoints G) :
    (adjointAt θ p).hom ≫ j = j ≫ (adjointAt φ (p ≫ j.hom.hom)).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    innerIso_hom_comp, ← Category.assoc j, hj, Category.assoc]

/-- Restrict conjugation by a point of the larger group along a normal embedding. -/
private theorem restrict_inner (j : G ⟶ H) [Mono j.hom.hom]
    (hn : (SubgroupFunctor.range j).IsNormal) (x : rationalPoints H) :
    ∃ e : G ≅ G, e.hom ≫ j = j ≫ (H.innerIso x).hom := by
  have hj : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  have hr := hj.comp_iso (H.innerIso x)
  have he : (SubgroupFunctor.range j).comap (H.innerIso x).inv = SubgroupFunctor.range j := by
    rw [← innerIso_inv_hom]
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun a => ?_
    rw [SubgroupFunctor.mem_comap, comp_innerIso_hom]
    constructor
    · intro ha
      have h := hn U (H.constantPoint x⁻¹ U)⁻¹ _ (by trivial) ha
      simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
    · exact hn U _ a (by trivial)
  rw [he] at hr
  exact ⟨hr.isoOfIsRepresentedBy hj, hr.isoOfIsRepresentedBy_hom_comp hj⟩

variable [CharZero k]

set_option maxHeartbeats 1000000 in
/-- Twisted conjugacy inside a central enlargement suffices for isomorphism of
the original neutral centralizers. -/
private theorem neutral_of_normal_conj (h : IsConnectedReductive G)
    {φ : H ≅ H} {j : G ⟶ H} [Mono j.hom.hom] (hn : (SubgroupFunctor.range j).IsNormal)
    (hj : j ≫ φ.hom = θ.hom ≫ j) (p d : rationalPoints G) (x : rationalPoints H)
    (hx : d ≫ j.hom.hom = (rationalTwist φ).conj x (p ≫ j.hom.hom)) :
    Nonempty (neutral θ d h ≅ neutral θ p h) := by
  obtain ⟨e, he⟩ := restrict_inner j hn x
  have ha : e.hom ≫ (adjointAt θ p).hom = (adjointAt θ d).hom ≫ e.hom := by
    have hr : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
    apply hr.hom_ext
    rw [Category.assoc, Category.assoc, he, adjoint_map hj p, ← Category.assoc e.hom,
      he, ← Category.assoc (adjointAt θ d).hom, adjoint_map hj d, hx, Category.assoc,
      Category.assoc, adjointAt_conj]
  have hr := (full h θ p).represents.comp_iso e.symm
  rw [fixed_comap_inv e.symm (adjointAt θ p).hom (adjointAt θ d).hom ha] at hr
  exact ⟨IdentityComponent.mapIso ((full h θ d).represents.isoOfIsRepresentedBy hr)⟩

/-- A connected subgroup fixed by the twisted adjoint factors through the neutral
component of the fixed group. -/
private theorem connected_le_neutral (hH : IsConnectedReductive H) (φ : H ≅ H)
    (p : rationalPoints H) [ConnectedSpace B.X.left] (b : B ⟶ H)
    (hb : SubgroupFunctor.range b ≤ endomorphismFixedSubgroup (adjointAt φ p).hom) :
    SubgroupFunctor.range b ≤ SubgroupFunctor.range
      (identityComponentι (full hH φ p).group ≫ (full hH φ p).hom) := by
  let C := full hH φ p
  let d := C.represents.liftOfLE b hb
  let f := IdentityComponent.factor C.group d
  have he : f ≫ (identityComponentι C.group ≫ C.hom) = b := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
    exact C.represents.liftOfLE_comp b hb
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨y ≫ f.hom.hom, by
    rw [Category.assoc, ← Grp.comp_hom_hom, he]⟩

set_option maxHeartbeats 1600000 in
/-- Both generators of the stable centralizer land in the neutral centralizer
of the enlarged group. The twisted centre lands in the connected torus. -/
private theorem stable_le_enlarged_neutral (p : rationalPoints G) :
    let C := full X.reductive X.twist (p ≫ X.j.hom.hom)
    SubgroupFunctor.range (stableι hG θ p) ≤
      (SubgroupFunctor.range (identityComponentι C.group ≫ C.hom)).comap X.j := by
  intro C
  let b := identityComponentι C.group ≫ C.hom
  have hb : IsClosedSubgroup b :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C.group).comp C.closed
  have hc := SubgroupPreimage.isClosedSubgroup X.j b hb
  change _ ≤ (SubgroupFunctor.range b).comap X.j
  rw [← SubgroupPreimage.range_inclusion]
  apply range_stableι_le hG θ p _ hc
  · rw [SubgroupPreimage.range_inclusion, ← X.overlap]
    suffices hz : SubgroupFunctor.range X.z ≤ SubgroupFunctor.range b from
      fun U _ hx => hz U hx
    apply connected_le_neutral
    intro U x hx
    have hcen := X.central U hx
    rw [← mem_fixed_iff_of_mem_center X.twist (p ≫ X.j.hom.hom) hcen]
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom, X.onCenter]
  · rw [SubgroupPreimage.range_inclusion]
    let D := full hG θ p
    let d := identityComponentι D.group ≫ D.hom
    suffices hd : SubgroupFunctor.range (d ≫ X.j) ≤ SubgroupFunctor.range b by
      intro U x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      change (y ≫ d.hom.hom) ≫ X.j.hom.hom ∈ (SubgroupFunctor.range b).carrier U
      apply hd U
      exact SubgroupFunctor.mem_range.mpr ⟨y, by rw [Grp.comp_hom_hom d X.j, Category.assoc]⟩
    apply connected_le_neutral
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hf : y ≫ d.hom.hom ∈ (endomorphismFixedSubgroup (adjointAt θ p).hom).carrier U := by
      apply D.represents.2.le U
      exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι D.group).hom.hom, by
        rw [Category.assoc]; rfl⟩
    rw [mem_endomorphismFixedSubgroup] at hf ⊢
    rw [Grp.comp_hom_hom d X.j, ← Category.assoc y, Category.assoc _ X.j.hom.hom,
      ← Grp.comp_hom_hom, ← adjoint_map X.onGroup p, Grp.comp_hom_hom (adjointAt θ p).hom X.j,
      ← Category.assoc (y ≫ d.hom.hom), hf]

end Enlargement

section Endpoints

variable {F : Type u} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {p : rationalPoints G}

set_option maxHeartbeats 1200000 in
/-- The local lift in the enlarged group gives the desired endpoint there. -/
private theorem enlarged_endpoint (X : CentralTorusQuotient hG θ)
    {c : AdelicCoset (stableι hG θ p)} {δ : AdelicGroupPoints F G}
    (hδ : c.HasEndpoint θ p δ) {V : Over (Spec (CommRingCat.of F))}
    (v : V ⟶ adelicSpec F) {y : V ⟶ G.X} (hy : y ∈ c.sections V v)
    (x : adelicSpec F ⟶ X.H.X) {U : Over (Spec (CommRingCat.of F))} (l : U ⟶ V)
    (hx : (l ≫ v ≫ x) * (l ≫ y ≫ X.j.hom.hom)⁻¹ ∈
      (SubgroupFunctor.range (stableι X.reductive X.twist (p ≫ X.j.hom.hom))).carrier U) :
    (l ≫ v) ≫ δ ≫ X.j.hom.hom =
      (l ≫ v) ≫ (x⁻¹ * (adelicPoint p ≫ X.j.hom.hom) * (x ≫ X.twist.hom.hom.hom)) := by
  have he := AdelicCoset.twistedConjugate_mul_of_mem X.reductive X.twist
    (p ≫ X.j.hom.hom) (l ≫ y ≫ X.j.hom.hom) hx
  rw [inv_mul_cancel_right] at he
  symm
  calc
    _ = AdelicCoset.twistedConjugate X.twist (p ≫ X.j.hom.hom) (l ≫ v ≫ x) := by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc _ (adelicPoint p),
        AdelicCoset.comp_adelicPoint, constantPoint_comp]
      simp only [AdelicCoset.twistedConjugate, Category.assoc]
    _ = _ := by
      rw [he, ← Category.assoc (l ≫ v), hδ U _ _ (c.pull v l y hy),
        AdelicCoset.comp_adelicPoint, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
        constantPoint_comp, AdelicCoset.twistedConjugate]
      simp only [Category.assoc, ← Grp.comp_hom_hom, X.onGroup]

variable {K : Type u} [Field K] [Algebra F K]

private theorem projected_map (j : G ⟶ H) (δ : AdelicGroupPoints F G) (ρ : 𝔸[F] →ₐ[F] K) :
    (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ δ) ≫
        ((GroupScheme.baseChange (baseMap F K)).map j).hom.hom =
      (baseChangeCoeffEquiv F K H).symm (Lie.affineMap H ρ (δ ≫ j.hom.hom)) := by
  change rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map j)
    ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ δ)) = _
  apply (baseChangeCoeffEquiv F K H).injective
  rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  simp only [Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

set_option maxHeartbeats 1400000 in
private theorem neutral_projected_enlargement [CharZero K] (X : CentralTorusQuotient hG θ)
    (δ ε : AdelicGroupPoints F G) (x : AdelicGroupPoints F X.H) (ρ : 𝔸[F] →ₐ[F] K)
    (hx : Lie.affineMap X.H ρ (δ ≫ X.j.hom.hom) =
      Lie.affineMap X.H ρ (x⁻¹ * (ε ≫ X.j.hom.hom) * (x ≫ X.twist.hom.hom.hom))) :
    Nonempty (neutral ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ δ))
        (hG.baseChange_fieldPoint (baseMap F K)) ≅
      neutral ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ ε))
        (hG.baseChange_fieldPoint (baseMap F K))) := by
  let bc := GroupScheme.baseChange (baseMap F K)
  have hj : (SubgroupFunctor.range X.j).IsRepresentedBy X.j := ⟨inferInstance, rfl⟩
  have : Mono (bc.map X.j).hom.hom := (hj.baseChange (baseMap F K)).1
  have hn : (SubgroupFunctor.range (bc.map X.j)).IsNormal := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact (normal_image X).baseChange _
  have ht : bc.map X.j ≫ (bc.mapIso X.twist).hom = (bc.mapIso θ).hom ≫ bc.map X.j := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, X.onGroup]
  apply neutral_of_normal_conj _ hn ht _ _
    ((baseChangeCoeffEquiv F K X.H).symm (Lie.affineMap X.H ρ x))
  rw [projected_map, projected_map, hx, projected_conjugate]

set_option maxHeartbeats 2200000 in
/-- The neutral centralizers are isomorphic over the completions outside a finite set.
The construction uses only the given endpoint and the stable stabilizer. -/
theorem cofinite_neutral_iso {c : AdelicCoset (stableι hG θ p)} {δ : AdelicGroupPoints F G}
    (hδ : c.HasEndpoint θ p δ) : {w | ¬ FiniteNeutralIso hG θ δ (adelicPoint p) w}.Finite := by
  obtain ⟨X⟩ := CentralTorusQuotient.nonempty hG θ
  let C := full X.reductive X.twist (p ≫ X.j.hom.hom)
  let b := identityComponentι C.group ≫ C.hom
  have hb : IsClosedSubgroup b :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C.group).comp C.closed
  obtain ⟨V, v, hf, hs, hl, y, hy⟩ := c.localSection
  obtain ⟨x, hx⟩ := cofinite_representatives c X.reductive X.j b hb
    (stable_le_enlarged_neutral X p) v y hy
  apply eventually_cofinite.mp
  filter_upwards [hx] with w hw
  let : CharZero (FiniteCompletion F w) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F w)).injective
  let ρ : 𝔸[F] →ₐ[F] FiniteCompletion F w := adeleProjection F (.inr w)
  let π : ringTest F (FiniteCompletion F w) ⟶ adelicSpec F := ringTestMap F ρ
  obtain ⟨U, a, l, hf', hs', hl', e⟩ := AdelicPair.pull_cover π v hf hs hl
  have hz := neutral_le_stable X.reductive X.twist (p ≫ X.j.hom.hom) U (hw U a l e)
  have he := enlarged_endpoint X hδ v hy x l hz
  refine neutral_projected_enlargement (K := FiniteCompletion F w) X δ (adelicPoint p) x ρ ?_
  change π ≫ δ ≫ X.j.hom.hom =
    π ≫ (x⁻¹ * (adelicPoint p ≫ X.j.hom.hom) * (x ≫ X.twist.hom.hom.hom))
  apply AdelicCoset.cancel_left_epi a
  rw [← Category.assoc a π, ← Category.assoc a π, e]
  exact he

end Endpoints

end OrbitalSign

/-- Local quasi-semisimplicity, comparison with the diagonal almost everywhere,
and invariance under adelic translation. -/
theorem adelicEndpointLocal : AdelicEndpointLocalStatement.{u} := by
  intro F _ _ G hG θ p hp
  obtain ⟨hq, hq'⟩ := orbitalEndpointQuasiSemisimple hG θ p hp
  obtain ⟨hb, ht⟩ := orbitalNeutralComparison hG θ p
  exact ⟨⟨hq, hb⟩, fun c δ hδ =>
    ⟨⟨hq' c δ hδ, OrbitalSign.cofinite_neutral_iso hδ⟩, ht c δ hδ⟩⟩

end Langlands.Stabilization.TwistedElliptic
