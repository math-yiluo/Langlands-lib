import Langlands.Stabilization.TwistedElliptic.CorrectionSecond
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof
import Langlands.Stabilization.TwistedElliptic.StableToralCentralizerProof
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Descent of differences of stable torus lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {F : Type u} [Field F]
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- In characteristic zero, a map from a torus that kills the geometric
points of the full kernel descends through an fppf quotient of tori. -/
theorem factor_of_geom_kernel [CharZero F] {X Y Z : GroupScheme (Spec (CommRingCat.of F))}
    (hX : IsTorus X) (hY : IsTorus Y) (hZ : IsTorus Z) {N : SubgroupFunctor X}
    {v : X ⟶ Y} (hv : RelativeRoot.IsFppfQuotient N v) (D : overClosure X ⟶ overClosure Z)
    (hd : ∀ x, onPoints v x = 1 → atGeom D x = 1) :
    ∃ g : overClosure Y ⟶ overClosure Z, (bc).map v ≫ g = D := by
  let p := (bc).map v
  have hq := hv.baseChange (toAlgebraicClosure F)
  have : Flat p.hom.hom.left := hq.1
  have : Surjective p.hom.hom.left := hq.2.1
  have := hX.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hX.smooth
  have := hY.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hZ.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom p.hom.hom.left := by
    have : IsAffineHom (p.hom.hom.left ≫ (overClosure Y).X.hom) := by rw [Over.w]; infer_instance
    exact IsAffineHom.of_comp _ (overClosure Y).X.hom
  have : IsAffineHom (kernel p).X.hom := by rw [← Over.w (kernelι p).hom.hom]; infer_instance
  have : LocallyOfFiniteType (kernel p).X.hom := by
    rw [← Over.w (kernelι p).hom.hom]; infer_instance
  have : Smooth (kernel p).X.hom := affineCartierSmooth _ _ inferInstance inferInstance
  have : IsReduced (kernel p).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (kernel p).X.hom
  have hk : kernelι p ≫ D = 0 := by
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro x
    let y : rationalPoints (overClosure X) := x ≫ (kernelι p).hom.hom
    have hy : rationalPoints.map p y = 1 :=
      (mem_range_kernelι_iff p y).mp ⟨x, rfl⟩
    have h : onPoints v (geomEquiv X y) = 1 := by
      rw [WeylPoints.onPoints_eq_atGeom, atGeom, MulEquiv.symm_apply_apply]
      exact (congrArg (geomEquiv Y) hy).trans (map_one _)
    have hz := hd _ h
    rw [atGeom, MulEquiv.symm_apply_apply, map_eq_one_iff _ (geomEquiv Z).injective] at hz
    change x ≫ ((kernelι p).hom.hom ≫ D.hom.hom) = x ≫ (1 : _ ⟶ _)
    rw [← Category.assoc, MonObj.comp_one]
    exact hz
  exact ⟨FpqcHomDescent.hom p D hk, FpqcHomDescent.fac p D hk⟩

variable {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G}

/-- The centralizer inside the identity component is itself a torus, even
when the full stable subgroup is disconnected. -/
private theorem neutral_torus (T : TorusResolution i) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ identityComponent I),
      IsTorus A.toGrp ∧ SubgroupFunctor.range a = torusCentralizer (T.s ≫ T.πI ≫ T.dI) := by
  have hI := T.coverI.isConnectedReductive
  have := hI.smooth
  have := hI.isAffineHom
  obtain ⟨B, b, f, hB, hb, hf⟩ := torusImageClosedTorusStatement F _ T.Ssc.toGrp T.maxSsc.1
    (T.s ≫ T.πI ≫ T.dI)
  obtain ⟨A, a, ha, r, hr⟩ := exists_maximalTorus_extension_of_finiteType _ b hB hb
  have he : (f ≫ r) ≫ a = T.s ≫ T.πI ≫ T.dI := by rw [Category.assoc, hr, hf]
  have hle := range_le_torusCentralizer_of_factor _ _ _ he
  refine ⟨A, a, ha.1, le_antisymm hle ?_⟩
  rw [← maximalTorusCentralizer F _ hI A a ha]
  intro U x hx V p t
  exact commute_of_mem_coverTorusCentralizer T.coverI T.maxSsc
    ((torusCentralizer (T.s ≫ T.πI ≫ T.dI)).comp_mem p hx) (hle V ⟨t, rfl⟩)

variable [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}

/-- A geometric stable point is a central point of the ambient group times
an element of the neutral component of the model. -/
private theorem central_neutral (M : StableModel L q) (x : Geom L.group) (hx : x ∈ L.I q) :
    ∃ z : Geom L.group, IsCentralPoint z ∧ ∃ y : Geom (identityComponent M.I),
      z * onPoints (identityComponentι M.I ≫ M.i) y = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨z, hz, d, hd, rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) a).mp ha
  refine ⟨geomEquiv L.group z, ?_, ?_⟩
  · apply InnerFormCochain.isCentralPoint_of_commute L.quasiSplit.isConnectedReductive
    intro g
    obtain ⟨b, rfl⟩ := (geomEquiv L.group).surjective g
    exact (commute_of_mem_center hz.1 b).map _
  · have hd' : d ∈ (SubgroupFunctor.range ((bc).map (identityComponentι M.I ≫ M.i))).carrier
        (Over.mk (𝟙 _)) := by
      rw [← M.identityGeometricIso_hom_comp, SubgroupFunctor.range_iso_comp]
      exact range_identityComponent_full_le _ _ _ _ hd
    obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hd'
    refine ⟨geomEquiv _ b, ?_⟩
    rw [map_mul, WeylPoints.onPoints_eq_atGeom, atGeom, MulEquiv.symm_apply_apply]
    rfl

/-- The full toral subgroup is divisible modulo its intersection with
the ambient centre. No connectedness of this subgroup is required. -/
theorem ker_divisible_mod_center_of_product (R : TorusResolution i)
    (hprod : ∀ x : Geom G, x ∈ (SubgroupFunctor.range i).carrier _ →
      ∃ z : Geom G, IsCentralPoint z ∧ ∃ y : Geom (identityComponent I),
        z * onPoints (identityComponentι I ≫ i) y = x)
    {n : ℕ} (hn : 0 < n)
    (x : Geom R.T.toGrp) (hx : onPoints R.v x = 1) :
    ∃ y : Geom R.T.toGrp, onPoints R.v y = 1 ∧ IsCentralPoint (onPoints R.t (x / y ^ n)) := by
  let w := R.s ≫ R.πI ≫ R.dI
  let j := identityComponentι I ≫ i
  have : Mono j.hom.hom := ((IdentityComponent.isClosedSubgroup_identityComponentι _).comp
    R.closed).mono_overHom
  have hker (t : Geom R.T.toGrp) : onPoints R.v t = 1 ↔
      onPoints R.t t ∈ (SubgroupFunctor.range i ⊓ torusCentralizer (w ≫ j)).carrier _ := by
    rw [torusCentralizer_eq_centralizer_range]
    simp only [w, j, Category.assoc]
    simpa only [S, toralCentralizer, Category.assoc] using!
      (R.geometricExact (AlgebraicClosure F)).2 t
  have hs := (hker x).mp hx
  obtain ⟨z, hz, u, hu⟩ := hprod _ hs.1
  obtain ⟨A, a, ha, he⟩ := neutral_torus R
  have hneutral : u ∈ (SubgroupFunctor.range a).carrier _ := by
    rw [he, ← torusCentralizer_comp_comap_of_mono _ j, SubgroupFunctor.mem_comap]
    have hz' : z ∈ (torusCentralizer (w ≫ j)).carrier _ := fun _ p _ => mem_center.mp hz _ p _
    apply (mul_mem_cancel_left hz').mp
    rw [show z * (u ≫ j.hom.hom) = onPoints R.t x from hu]
    exact hs.2
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hneutral
  obtain ⟨c, hc⟩ := geom_divisible ha hn b
  let d := onPoints a c
  have hd : d ^ n = u := by rw [show d = onPoints a c from rfl, ← map_pow, hc]; exact hb
  have hm : onPoints j d ∈ (SubgroupFunctor.range i ⊓ torusCentralizer (w ≫ j)).carrier _ := by
    constructor
    · exact ⟨onPoints (identityComponentι I) d, (StableIndexCount.onPoints_comp _ _ d).symm⟩
    · change d ∈ ((torusCentralizer (w ≫ j)).comap j).carrier _
      rw [torusCentralizer_comp_comap_of_mono, ← he]
      exact ⟨c, rfl⟩
  have hm' : onPoints j d ∈ R.S.carrier _ := by
    rw [torusCentralizer_eq_centralizer_range] at hm
    simpa only [S, toralCentralizer, w, j, Category.assoc] using hm
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (R.contains _ hm')
  change onPoints R.t y = onPoints j d at hy
  refine ⟨y, (hker y).mpr (by rw [hy]; exact hm), ?_⟩
  rw [map_div, map_pow, hy, ← map_pow, hd, ← hu, mul_div_cancel_right]
  exact hz

/-- Divisibility modulo the ambient centre for a stable model. -/
theorem ker_divisible_mod_center (R : TorusResolution M.i) {n : ℕ} (hn : 0 < n)
    (x : Geom R.T.toGrp) (hx : onPoints R.v x = 1) :
    ∃ y : Geom R.T.toGrp, onPoints R.v y = 1 ∧ IsCentralPoint (onPoints R.t (x / y ^ n)) := by
  apply R.ker_divisible_mod_center_of_product _ hn x hx
  intro g hg
  apply central_neutral M g
  rw [← M.range_onPoints]
  exact SubgroupFunctor.mem_range.mp hg

namespace Alignment

section

variable {H J : GroupScheme (Spec (CommRingCat.of F))} [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j} {e : overClosure G ≅ overClosure H}
  (A : T.Alignment R (geomIso e))

/-- Alignment preserves and reflects ambient centrality on the torus. -/
theorem central_iff (x : Geom T.T.toGrp) :
    IsCentralPoint (onPoints R.t (geomIso A.t x)) ↔ IsCentralPoint (onPoints T.t x) := by
  let a := (geomIso e).trans (MulAut.conj (onPoints j A.k))
  have h : onPoints R.t (geomIso A.t x) = a (onPoints T.t x) := A.ambient x
  rw [h]
  constructor
  · intro hx
    apply InnerFormCochain.isCentralPoint_of_commute T.coverG.isConnectedReductive
    intro g
    apply (commute_iff_eq _ _).mpr
    apply a.injective
    rw [map_mul, map_mul]
    exact (commute_of_mem_center hx (a g)).eq
  · intro hx
    apply InnerFormCochain.isCentralPoint_of_commute R.coverG.isConnectedReductive
    intro g
    obtain ⟨g, rfl⟩ := a.surjective g
    exact (commute_of_mem_center hx g).map a

include A in
/-- A difference trivial on the central part of the kernel and projecting
to the identity on the entire kernel descends to the quotient torus. -/
theorem factor_difference_of_divisible
    (hdiv : ∀ {n : ℕ}, 0 < n → ∀ x : Geom R.T.toGrp, onPoints R.v x = 1 →
      ∃ y : Geom R.T.toGrp, onPoints R.v y = 1 ∧ IsCentralPoint (onPoints R.t (x / y ^ n)))
    (D : overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp)
    (hc : ∀ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom D x = 1)
    (hd : ∀ x, onPoints T.v x = 1 → onPoints R.r (onPoints R.f (atGeom D x)) = 1) :
    ∃ g : overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp, (bc).map T.v ≫ g = D := by
  apply factor_of_geom_kernel T.maxT.1 T.torusV R.maxSsc.1 T.quotient
  intro x hx
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_rf_eq_one R
  obtain ⟨y, hy, hz⟩ := hdiv hn (geomIso A.t x)
    (by rw [A.quotient, hx, map_one])
  obtain ⟨y, rfl⟩ := (geomIso A.t).surjective y
  rw [A.quotient, map_eq_one_iff _ (geomIso A.c).injective] at hy
  have hz' := (A.central_iff (x / y ^ n)).mp (by rw [map_div, map_pow]; exact hz)
  have h := hc _ (by rw [map_div, map_pow, hx, hy, one_pow, div_self']) hz'
  have he : atGeom D (x / y ^ n) = atGeom D x / (atGeom D y) ^ n := by
    simp only [atGeom, map_div, map_pow]
  rwa [he, hk _ (hd y hy), div_one] at h

end

variable {T : TorusResolution i} {R : TorusResolution M.i} {e : overClosure G ≅ overClosure L.group}
  (A : T.Alignment R (geomIso e))

include A in
/-- A difference trivial on the central part of the kernel and projecting
to the identity on the entire kernel descends to the quotient torus. -/
theorem factor_difference (D : overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp)
    (hc : ∀ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom D x = 1)
    (hd : ∀ x, onPoints T.v x = 1 → onPoints R.r (onPoints R.f (atGeom D x)) = 1) :
    ∃ g : overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp, (bc).map T.v ≫ g = D := by
  exact A.factor_difference_of_divisible (fun hn => R.ker_divisible_mod_center hn) D hc hd

end Alignment
end Langlands.Stabilization.TwistedElliptic.TorusResolution
