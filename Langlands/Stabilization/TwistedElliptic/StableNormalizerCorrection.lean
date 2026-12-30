import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementReductionProof
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.CorrectionSecond
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage
import Langlands.GroupScheme.SimplyConnected.CenterCharacterQuotient
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.PointedMorphismDescent
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry
import Langlands.GroupScheme.Derived.CentralIntersectionReduction

/-! # Lifting the difference from a stable normalizer -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 StableIndexCount WeylPoints

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace NormalizerLift

variable {F : Type u} [Field F] {G D C H : GroupScheme (Spec (CommRingCat.of F))}
  {T B S V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

private theorem geom_factor (t : T.toGrp ⟶ H) (ht : IsClosedSubgroup t)
    (hs : IsTorus S.toGrp) (f : overClosure S.toGrp ⟶ overClosure H)
    (h : ∀ x, ∃ y, onPoints t y = atGeom f x) :
    ∃ g : overClosure S.toGrp ⟶ overClosure T.toGrp, g ≫ (BC).map t = f := by
  have := (hs.baseChange («K» := AlgebraicClosure F)).isConnectedReductive_of_fieldSplitting.smooth
  have : IsReduced (overClosure S.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure S.toGrp).X.hom
  apply SubgroupFunctor.exists_factor_of_algClosed_points (ht.baseChange bF)
  intro a ha
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp ha
  obtain ⟨y, hy⟩ := h (geomEquiv S.toGrp x)
  refine SubgroupFunctor.mem_range.mpr ⟨(geomEquiv T.toGrp).symm y, ?_⟩
  apply (geomEquiv H).injective
  rw [onPoints_eq_atGeom] at hy
  simpa only [atGeom, rationalPoints.map_apply, MulEquiv.symm_apply_apply] using hy

/-- Lift the difference of two torus maps related by inner conjugation,
normalizing the lift at the unit before using the pointed morphism theorem. -/
private theorem lift_commutator {d : D ⟶ G} {π : C ⟶ D}
    (hc : IsSimplyConnectedDerivedCover d π) (a : G ⟶ H) (i : S.toGrp ⟶ G)
    (t : T.toGrp ⟶ H) (s : B.toGrp ⟶ C) (ht : IsClosedSubgroup t) (_hs : IsClosedSubgroup s)
    (hS : IsTorus S.toGrp) (hB : IsTorus B.toGrp)
    (hp : (SubgroupFunctor.range t).comap ((π ≫ d) ≫ a) ≤ SubgroupFunctor.range s)
    (k : Geom G) (hi : ∀ x, ∃ y, onPoints t y = onPoints a (onPoints i x))
    (hn : ∀ x, ∃ y, onPoints t y = onPoints a (k * onPoints i x * k⁻¹)) :
    ∃ Z : overClosure S.toGrp ⟶ overClosure B.toGrp, ∀ x,
      onPoints ((π ≫ d) ≫ a) (onPoints s (atGeom Z x)) =
        onPoints a (k * onPoints i x * k⁻¹ * (onPoints i x)⁻¹) := by
  let X := (overClosure S.toGrp).X
  let r := (geomEquiv G).symm k
  let e := (overClosure G).innerIso r
  let f := (BC).map i ≫ e.hom
  obtain ⟨b, hb⟩ := geom_factor t ht hS (f ≫ (BC).map a) (by
    intro x
    simp only [f, atGeom_comp', ← onPoints_eq_atGeom, ← geomIso_eq_atGeom, e, r,
      InnerFormTransport.geomIso_innerIso]
    exact hn x)
  obtain ⟨b₀, hb₀⟩ := geom_factor t ht hS ((BC).map i ≫ (BC).map a) (by
    intro x
    simp only [atGeom_comp', ← onPoints_eq_atGeom]
    exact hi x)
  let x := (overClosure G).constantPoint r X
  let y := ((BC).map i).hom.hom
  obtain ⟨c, h⟩ := hc.exists_comp_eq_commutator
    (baseChangePointsEquiv bF G X x) (baseChangePointsEquiv bF G X y)
  let u := (baseChangePointsEquiv bF C X).symm c
  have hu : u ≫ ((BC).map (π ≫ d)).hom.hom = f.hom.hom * y⁻¹ := by
    apply (baseChangePointsEquiv bF G X).injective
    rw [baseChangePointsEquiv_comp, show baseChangePointsEquiv bF C X u = c from
      MulEquiv.apply_symm_apply _ _, h]
    simp only [f, e, Grp.comp_hom_hom, comp_innerIso_hom, map_mul, map_inv, x, y, X]
  let p := (BC).map ((π ≫ d) ≫ a)
  have hu' : u ≫ p.hom.hom = (b.hom.hom * b₀.hom.hom⁻¹) ≫ ((BC).map t).hom.hom := by
    rw [show p = (BC).map (π ≫ d) ≫ (BC).map a from Functor.map_comp _ _ _,
      Grp.comp_hom_hom, ← Category.assoc, hu, MonObj.mul_comp, GrpObj.inv_comp,
      MonObj.mul_comp, GrpObj.inv_comp, ← Grp.comp_hom_hom b, hb, ← Grp.comp_hom_hom b₀, hb₀]
    rfl
  have hpre := SubgroupFunctor.baseChange_mono bF hp
  rw [SubgroupFunctor.comap_baseChange, ← SubgroupFunctor.range_baseChangeHom,
    ← SubgroupFunctor.range_baseChangeHom] at hpre
  have hm : u ∈ (SubgroupFunctor.range ((BC).map s)).carrier X := by
    apply hpre X
    rw [SubgroupFunctor.mem_comap]
    exact SubgroupFunctor.mem_range.mpr ⟨_, hu'.symm⟩
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hm
  let z' := z * ((1 : X ⟶ X) ≫ z)⁻¹
  have h1 : η[X] ≫ z' = η[(overClosure B.toGrp).X] := by
    unfold z'
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
      MonObj.comp_one, MonObj.one_eq_one, mul_inv_cancel, MonObj.one_eq_one]
  let Z := (hS.baseChange («K» := AlgebraicClosure F)).homOfPointedMorphism
    (hB.baseChange («K» := AlgebraicClosure F)) z' h1
  have hz' : Z.hom.hom ≫ ((BC).map s).hom.hom ≫ ((BC).map (π ≫ d)).hom.hom =
      f.hom.hom * y⁻¹ := by
    change z' ≫ _ = _
    simp only [z', MonObj.mul_comp, GrpObj.inv_comp, ← Category.assoc z, hz,
      Category.assoc (1 : X ⟶ X), hu, MonObj.comp_mul, GrpObj.comp_inv, y,
      MonObj.one_comp, inv_one, mul_one]
  refine ⟨Z, fun w => ?_⟩
  rw [onPoints_comp, onPoints_eq_atGeom (π ≫ d), onPoints_eq_atGeom s, ← atGeom_comp',
    ← atGeom_comp']
  apply congrArg (onPoints a)
  have heq : atGeom (Z ≫ (BC).map s ≫ (BC).map (π ≫ d)) w =
      atGeom f w * (atGeom ((BC).map i) w)⁻¹ := by
    simp only [atGeom, rationalPoints.map_apply, Grp.comp_hom_hom, hz', MonObj.comp_mul,
      GrpObj.comp_inv, map_mul, map_inv, y]
  rw [heq, atGeom_comp' ((BC).map i) e.hom, ← onPoints_eq_atGeom, ← geomIso_eq_atGeom]
  exact congrArg (· * (onPoints i w)⁻¹) (InnerFormTransport.geomIso_innerIso k _)

open GeometricRoot

/-- Split the torus inclusion over the algebraic closure by splitting
restriction on characters. -/
private theorem retract (s : S.toGrp ⟶ T.toGrp) (hs : IsClosedSubgroup s)
    (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) :
    ∃ p : overClosure T.toGrp ⟶ overClosure S.toGrp, (BC).map s ≫ p = 𝟙 _ := by
  have h₁ : IsSplitTorus (geometric S).toGrp :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure S hS
  have h₂ : IsSplitTorus (geometric T).toGrp :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure T hT
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite h₁).1
  let f := (characterLattice.precompose (geomTorusMap s)).toIntLinearMap
  have hf : Function.Surjective f :=
    characterLattice.precompose_surjective_of_closedSubgroup_splitTorus (geomTorusMap s) h₂
      (hs.baseChange bF)
  obtain ⟨r, hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨p, hp⟩ := h₁.exists_hom_of_characterMap r.toAddMonoidHom
  have h : geomTorusMap s ≫ p = 𝟙 _ := by
    apply h₁.hom_ext_of_characters
    intro χ
    rw [Category.assoc, hp, Category.id_comp]
    exact LinearMap.congr_fun hr χ
  exact ⟨CommGroupScheme.groupHom p, congrArg (fun u => CommGroupScheme.groupHom u) h⟩

/-- Descend through a quotient whose kernel is the given torus. -/
private theorem descend (s : S.toGrp ⟶ T.toGrp) (v : T.toGrp ⟶ V.toGrp)
    (h : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) v)
    (hT : IsTorus T.toGrp) (hV : IsTorus V.toGrp)
    (D : overClosure T.toGrp ⟶ overClosure B.toGrp) (hD : (BC).map s ≫ D = 0) :
    ∃ K : overClosure V.toGrp ⟶ overClosure B.toGrp, (BC).map v ≫ K = D := by
  have := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom v.hom.hom.left := by
    have : IsAffineHom (v.hom.hom.left ≫ V.toGrp.X.hom) := by rw [Over.w]; infer_instance
    exact IsAffineHom.of_comp _ V.toGrp.X.hom
  let q := (BC).map v
  have : QuasiCompact q.hom.hom.left := MorphismProperty.of_isPullback
    (baseChange_map_isPullback bF v).flip inferInstance
  have : Flat q.hom.hom.left := MorphismProperty.of_isPullback
    (baseChange_map_isPullback bF v).flip h.1
  have : Surjective q.hom.hom.left := MorphismProperty.of_isPullback
    (baseChange_map_isPullback bF v).flip h.2.1
  have hk : GroupScheme.kernelι q ≫ D = 0 := by
    let j := (GroupScheme.kernelι q).hom.hom
    have hj := (mem_range_kernelι_iff q j).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)
    have hm : j ∈ (SubgroupFunctor.range ((BC).map s)).carrier _ := by
      rw [SubgroupFunctor.range_baseChangeHom, ← h.2.2.2, SubgroupFunctor.mem_baseChange,
        mem_range_kernelι_iff, ← baseChangePointsEquiv_comp]
      exact (congrArg (baseChangePointsEquiv bF V.toGrp _) hj).trans (map_one _)
    obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hm
    apply Grp.hom_ext
    change j ≫ D.hom.hom = 1
    rw [← ha, Category.assoc, ← Grp.comp_hom_hom, hD]
    exact MonObj.comp_one _
  exact ⟨FpqcHomDescent.hom q D hk, FpqcHomDescent.fac q D hk⟩

variable {I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R : TorusResolution i} (P : AdelicPair R)

private theorem enlarged_cover : IsSimplyConnectedDerivedCover (R.dG ≫ P.j) R.πG := by
  have h : Nonempty (CentralFactor (𝟙 P.H) P.j) := by
    refine ⟨⟨P.j, Category.comp_id _, P.closedJ, (derivedSubgroup_total_admissible _).1, ?_⟩⟩
    intro U x
    obtain ⟨V, p, hf, hs, hl, z, g, hz, he⟩ := P.local_product U x
    refine ⟨V, p, hf, hs, hl, z, g ≫ P.j.hom.hom, P.central V hz, ⟨g, rfl⟩, ?_⟩
    simpa using he
  obtain ⟨Q⟩ := h
  have he : Q.inclusion = P.j := (Category.comp_id Q.inclusion).symm.trans Q.comp
  have : IsOpenImmersion (𝟙 G : G ⟶ G).hom.hom.left := by
    change IsOpenImmersion (𝟙 G.X.left)
    infer_instance
  simpa only [he, Category.id_comp] using Q.derivedCover P.reductive this R.coverG

private theorem enlarged_normalizes (k : Geom G)
    (hn : ∀ x, ∃ y, onPoints R.t y = k * onPoints R.t x * k⁻¹) (x : Geom P.T.toGrp) :
    ∃ y, onPoints P.t y = onPoints P.j k * onPoints P.t x * (onPoints P.j k)⁻¹ := by
  have : Surjective (subgroupMultiplication P.z P.j).left := P.surjective
  have : LocallyOfFinitePresentation (subgroupMultiplication P.z P.j).left := P.presentation
  let m := subgroupMultiplication P.z P.j
  let u := onPoints P.t x
  obtain ⟨a, ha⟩ := exists_lift_of_surjective (K := AlgebraicClosure F) m.left u.left
  have h : ∃ (z : Geom P.Z.toGrp) (g : Geom G), onPoints P.z z * onPoints P.j g = u := by
    let w : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F
        (AlgebraicClosure F))) ⟶ P.Z.toGrp.X ⊗ G.X := Over.homMk a (by
      rw [← Over.w m, reassoc_of% ha]
      exact Over.w u)
    have hw : w ≫ m = u := Over.OverMorphism.ext ha
    rw [← CategoryTheory.CartesianMonoidalCategory.lift_comp_fst_snd w,
      show m = subgroupMultiplication P.z P.j from rfl, comp_subgroupMultiplication] at hw
    exact ⟨w ≫ CartesianMonoidalCategory.fst _ _, w ≫ CartesianMonoidalCategory.snd _ _, hw⟩
  obtain ⟨z, g, hg⟩ := h
  have hz : onPoints P.z z ∈ (SubgroupFunctor.range P.z).carrier _ := ⟨z, rfl⟩
  have hg' : g ∈ (SubgroupFunctor.range R.t).carrier _ := by
    rw [← P.restrictT, SubgroupFunctor.mem_comap]
    apply (mul_mem_cancel_left (P.z_le_t _ hz)).mp
    exact hg.symm ▸ (show u ∈ (SubgroupFunctor.range P.t).carrier _ from ⟨x, rfl⟩)
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hg'
  change onPoints R.t b = g at hb
  obtain ⟨c, hc⟩ := hn b
  rw [hb] at hc
  obtain ⟨z', hz'⟩ := SubgroupFunctor.mem_range.mp (P.z_le_t _ hz)
  change onPoints P.t z' = onPoints P.z z at hz'
  refine ⟨z' * onPoints P.incl c, ?_⟩
  change onPoints P.z z * onPoints P.j g = onPoints P.t x at hg
  rw [map_mul, hz', ← onPoints_comp, P.incl_spec, onPoints_comp, hc, map_mul, map_mul,
    map_inv, ← hg, ← mul_assoc (onPoints P.j k),
    (commute_of_mem_center (P.central _ hz) (onPoints P.j k)).symm.eq]
  simp only [mul_assoc]

private theorem id_points (x : Geom H) : onPoints (𝟙 H) x = x := by
  change x ≫ (𝟙 H : H ⟶ H).hom.hom = x
  rw [Grp.id_hom_hom, Category.comp_id]

private theorem ambient_torus_eq : R.tsc ≫ P.ambientCover = R.r ≫ P.incl ≫ P.t := by
  rw [P.incl_spec, ← Category.assoc R.r, R.r_spec]
  simp only [AdelicPair.ambientCover, Category.assoc]

private theorem ambient_lift (k : Geom G)
    (hn : ∀ x, ∃ y, onPoints R.t y = k * onPoints R.t x * k⁻¹) :
    ∃ U : overClosure P.T.toGrp ⟶ overClosure R.Tsc.toGrp, ∀ x,
      onPoints P.t (onPoints P.incl (onPoints R.r (atGeom U x))) =
        onPoints P.j k * onPoints P.t x * (onPoints P.j k)⁻¹ * (onPoints P.t x)⁻¹ := by
  have hp : (SubgroupFunctor.range P.t).comap ((R.πG ≫ R.dG ≫ P.j) ≫ 𝟙 P.H) ≤
      SubgroupFunctor.range R.tsc := by
    rw [Category.comp_id, ← P.ambientCover_torus_centralizer]
    exact fun U _ hx => P.ambient_torus_centralized U hx
  obtain ⟨U, hu⟩ := lift_commutator (enlarged_cover P) (𝟙 P.H) P.t P.t R.tsc
    P.maxT.2.1 R.maxTsc.2.1 P.maxT.1 R.maxTsc.1 hp (onPoints P.j k)
    (fun x => ⟨x, (id_points _).symm⟩) (by
      intro x
      rw [id_points]
      exact enlarged_normalizes P k hn x)
  refine ⟨U, fun x => ?_⟩
  have h := hu x
  rw [Category.comp_id, ← onPoints_comp, ← AdelicPair.ambientCover, ambient_torus_eq P,
    id_points] at h
  simpa only [onPoints_comp] using h

private theorem stable_lift (k : Geom I)
    (hn : ∀ x, ∃ y, onPoints R.t y = onPoints i k * onPoints R.t x * (onPoints i k)⁻¹) :
    ∃ Z : overClosure P.S.toGrp ⟶ overClosure R.Ssc.toGrp, ∀ x,
      onPoints P.t (onPoints P.incl (onPoints R.r (onPoints R.f (atGeom Z x)))) =
        onPoints P.j (onPoints i k) * onPoints P.t (onPoints P.s x) *
          (onPoints P.j (onPoints i k))⁻¹ * (onPoints P.t (onPoints P.s x))⁻¹ := by
  obtain ⟨Q⟩ := LiftedConjugation.stableFactor P.flat P.surjective P.presentation R.closed
    P.closedJ P.closedA P.central P.contains P.restrict
  have hc := Q.derivedCover P.connected (e := identityComponentι I) inferInstance R.coverI
  have he : (R.πI ≫ R.dI ≫ identityComponentι I ≫ Q.inclusion) ≫ P.a = P.stableCover := by
    rw [P.stableCover_eq]
    simp only [Category.assoc, Q.comp]
  have hp : (SubgroupFunctor.range P.t).comap
      ((R.πI ≫ R.dI ≫ identityComponentι I ≫ Q.inclusion) ≫ P.a) ≤ SubgroupFunctor.range R.s := by
    rw [he, ← P.stableCover_torus_centralizer]
    exact fun U _ hx => P.stable_torus_centralized U hx
  have hi (x : Geom P.S.toGrp) : onPoints P.a (onPoints P.stableTorusInclusion x) =
      onPoints P.t (onPoints P.s x) := by
    rw [← onPoints_comp, P.stableTorusInclusion_spec, onPoints_comp]
  have hk : onPoints P.a (onPoints Q.inclusion k) = onPoints P.j (onPoints i k) := by
    rw [← onPoints_comp, Q.comp, onPoints_comp]
  obtain ⟨Z, hz⟩ := lift_commutator hc P.a P.stableTorusInclusion P.t R.s
    P.maxT.2.1 R.maxSsc.2.1 P.torusS R.maxSsc.1 hp (onPoints Q.inclusion k)
    (fun x => ⟨_, (hi x).symm⟩) (by
      intro x
      rw [map_mul, map_mul, map_inv, hi, hk]
      exact enlarged_normalizes P _ hn _)
  refine ⟨Z, fun x => ?_⟩
  have h := hz x
  rw [he, ← onPoints_comp, P.stableCover_torus, map_mul, map_mul, map_mul, map_inv,
    map_inv, hi, hk] at h
  simpa only [onPoints_comp] using h

private theorem incl_inj : Function.Injective (onPoints P.incl) := by
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  intro x y h
  apply onPoints_injective R.t
  apply onPoints_injective P.j
  rw [← onPoints_comp, ← onPoints_comp, ← P.incl_spec, onPoints_comp, onPoints_comp, h]

private theorem in_auxiliary_center (x : Geom R.T.toGrp)
    (hx : onPoints R.v x = 1) (hc : IsCentralPoint (onPoints R.t x)) :
    ∃ z : Geom P.Z.toGrp, onPoints P.z z = onPoints P.j (onPoints R.t x) := by
  have hm : onPoints R.t x ∈ (SubgroupFunctor.range i).carrier _ :=
    (((R.geometricExact (AlgebraicClosure F)).2 x).mp hx).1
  have hj : onPoints R.t x ∈ ((SubgroupFunctor.range P.z).comap P.j).carrier _ := by
    rw [P.overlap]
    exact ⟨hc, hm⟩
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range] at hj
  exact hj

private theorem stable_root (x : Geom R.T.toGrp) {n : ℕ} (w : Geom P.Z.toGrp)
    (he : onPoints P.z (w ^ n) = onPoints P.j (onPoints R.t x)) :
    ∃ s : Geom P.S.toGrp, onPoints P.incl x = onPoints P.s s ^ n ∧
      onPoints P.t (onPoints P.s s) = onPoints P.z w := by
  have hw : onPoints P.z w ∈ (SubgroupFunctor.range P.z).carrier _ := ⟨w, rfl⟩
  have h : onPoints P.z w ∈ (SubgroupFunctor.range (P.s ≫ P.t)).carrier _ :=
    P.mem_stableTorus_iff.mpr ⟨P.contains _ hw, P.z_le_t _ hw⟩
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp h
  change onPoints (P.s ≫ P.t) s = onPoints P.z w at hs
  rw [onPoints_comp] at hs
  have : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  refine ⟨s, ?_, hs⟩
  apply onPoints_injective P.t
  rw [← onPoints_comp, P.incl_spec, onPoints_comp, ← he, map_pow, map_pow, hs]

/-- The stable lift kills the entire intersection with the centre, using
roots on the auxiliary central torus. -/
private theorem kills_center (k : Geom G)
    (Z : overClosure P.T.toGrp ⟶ overClosure R.Ssc.toGrp)
    (hz : ∀ x, onPoints P.t (onPoints P.incl (onPoints R.r (onPoints R.f
      (atGeom Z (onPoints P.s x))))) = onPoints P.j k * onPoints P.t (onPoints P.s x) *
        (onPoints P.j k)⁻¹ * (onPoints P.t (onPoints P.s x))⁻¹)
    (x : Geom R.T.toGrp) (hx : onPoints R.v x = 1) (hc : IsCentralPoint (onPoints R.t x)) :
    atGeom Z (onPoints P.incl x) = 1 := by
  obtain ⟨z, he⟩ := in_auxiliary_center P x hx hc
  obtain ⟨n, hn, hker⟩ := pow_eq_one_of_rf_eq_one R
  obtain ⟨w, rfl⟩ := geom_divisible P.torus hn z
  obtain ⟨s, hpow, hs⟩ := stable_root P x w he
  have hw : onPoints P.z w ∈ (SubgroupFunctor.range P.z).carrier _ := ⟨w, rfl⟩
  have : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  have hk : onPoints R.r (onPoints R.f (atGeom Z (onPoints P.s s))) = 1 := by
    apply incl_inj P
    apply onPoints_injective P.t
    rw [hz, hs, (commute_of_mem_center (P.central _ hw) (onPoints P.j k)).symm.eq,
      mul_inv_cancel_right, mul_inv_cancel, map_one, map_one]
  rw [hpow]
  simpa only [atGeom, map_pow] using hker _ hk

include P in
/-- An adelic pair suffices to split the commutator of a subgroup point
normalizing the ambient torus, with the stable lift trivial on the central kernel. -/
theorem correction (k : Geom I)
    (hn : ∀ x, ∃ y, onPoints R.t y = onPoints i k * onPoints R.t x * (onPoints i k)⁻¹) :
    ∃ (Z : overClosure R.T.toGrp ⟶ overClosure R.Ssc.toGrp)
      (K : overClosure R.V.toGrp ⟶ overClosure R.Tsc.toGrp),
      (∀ x, onPoints R.v x = 1 → IsCentralPoint (onPoints R.t x) → atGeom Z x = 1) ∧
      ∀ x, onPoints i k * onPoints R.t x * (onPoints i k)⁻¹ * (onPoints R.t x)⁻¹ =
        onPoints R.t (onPoints R.r (onPoints R.f (atGeom Z x) * atGeom K (onPoints R.v x))) := by
  obtain ⟨U, hu⟩ := ambient_lift P (onPoints i k) hn
  obtain ⟨Z₀, hz₀⟩ := stable_lift P k hn
  obtain ⟨p, hp⟩ := retract P.s P.closedS P.torusS P.maxT.1
  let Z := p ≫ Z₀
  have hz (x : Geom P.S.toGrp) : atGeom Z (onPoints P.s x) = atGeom Z₀ x := by
    rw [onPoints_eq_atGeom, ← atGeom_comp', show (BC).map P.s ≫ Z = Z₀ by
      rw [show Z = p ≫ Z₀ from rfl, ← Category.assoc, hp, Category.id_comp]]
  have : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  let d := U / (Z ≫ (BC).map R.f)
  have hzero : (BC).map P.s ≫ d = 0 := by
    apply hom_ext_geom_reductive P.torusS.isConnectedReductive_of_fieldSplitting
      R.maxTsc.1.isConnectedReductive_of_fieldSplitting
    intro x
    obtain ⟨n, hn', hker⟩ := pow_eq_one_of_r_eq_one R
    obtain ⟨y, rfl⟩ := geom_divisible P.torusS hn' x
    have hk : onPoints R.r (atGeom d (onPoints P.s y)) = 1 := by
      rw [show d = U / _ from rfl, atGeom_div, atGeom_comp', ← onPoints_eq_atGeom, hz,
        map_div, div_eq_one]
      apply incl_inj P
      apply onPoints_injective P.t
      rw [hu, hz₀]
    rw [atGeom_comp', ← onPoints_eq_atGeom]
    have h1 : ∀ w : Geom P.S.toGrp, atGeom (0 : overClosure P.S.toGrp ⟶
        overClosure R.Tsc.toGrp) w = 1 := by
      intro w
      unfold atGeom
      change geomEquiv _ (_ ≫ (1 : _ ⟶ _)) = 1
      rw [MonObj.comp_one, map_one]
    rw [h1]
    simpa only [atGeom, map_pow] using hker _ hk
  obtain ⟨K, hK⟩ := descend P.s P.v P.quotient P.maxT.1 R.torusV d hzero
  refine ⟨(BC).map P.incl ≫ Z, K, fun x hx hc => ?_, fun x => ?_⟩
  · rw [atGeom_comp', ← onPoints_eq_atGeom]
    apply kills_center P (onPoints i k) Z _ x hx hc
    intro y
    rw [hz, hz₀]
  · have he (y : Geom P.T.toGrp) : onPoints R.f (atGeom Z y) * atGeom K (onPoints P.v y) =
        atGeom U y := by
      rw [onPoints_eq_atGeom P.v, ← atGeom_comp', hK, show d = U / _ from rfl,
        atGeom_div, atGeom_comp' Z _, ← onPoints_eq_atGeom R.f, mul_comm, div_mul_cancel]
    have : Mono P.j.hom.hom := P.closedJ.mono_overHom
    apply onPoints_injective P.j
    rw [atGeom_comp', ← onPoints_eq_atGeom, ← P.v_spec, onPoints_comp, he,
      ← onPoints_comp R.t P.j, ← P.incl_spec, onPoints_comp, hu, ← onPoints_comp P.incl,
      P.incl_spec, onPoints_comp, map_mul, map_mul, map_mul, map_inv, map_inv]

end NormalizerLift

/-- Split the commutator with a stable normalizer into a stable lift and
a map out of the quotient torus. -/
theorem stableNormalizerCorrection {F : Type u} [Field F] [NumberField F]
    {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i) (k : Geom L.group) (hk : k ∈ L.I q)
    (hn : ∀ x, ∃ y, onPoints R.t y = k * onPoints R.t x * k⁻¹) :
    ∃ (Z : overClosure R.T.toGrp ⟶ overClosure R.Ssc.toGrp)
      (K : overClosure R.V.toGrp ⟶ overClosure R.Tsc.toGrp),
      (∀ x, onPoints R.v x = 1 → IsCentralPoint (onPoints R.t x) → atGeom Z x = 1) ∧
      ∀ x, k * onPoints R.t x * k⁻¹ * (onPoints R.t x)⁻¹ =
        onPoints R.t (onPoints R.r (onPoints R.f (atGeom Z x) * atGeom K (onPoints R.v x))) := by
  obtain ⟨P⟩ := enlargement_nonempty M R R.coverI.isConnectedReductive
    (stableModelGeneration M).1 (stableModelGeneration M).2
  obtain ⟨a, rfl⟩ := InnerComparison.lift_mem M hk
  exact NormalizerLift.correction P.toAdelicPair a hn

end Langlands.Stabilization.TwistedElliptic.TorusResolution
