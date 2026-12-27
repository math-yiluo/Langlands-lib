import Langlands.Stabilization.TwistedElliptic.MarkedBoundary
import Langlands.Topology.ComplexCharacterExtension
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # Dual torus complex for the boundary calculation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

variable {F : Type} [Field F] {L : QuasiSplitChart F}
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

namespace TorusDual

variable {S U : CommGroupScheme (Spec (CommRingCat.of F))}

abbrev Points (S : CommGroupScheme (Spec (CommRingCat.of F))) := Multiplicative (Adelic.X S) →* ℂˣ

def push (f : S.toGrp ⟶ U.toGrp) : Multiplicative (Adelic.X S) →* Multiplicative (Adelic.X U) :=
  (CommGroupScheme.postcompose (geomTorusMap f) (Gm _)).toMultiplicative

def pull (f : S.toGrp ⟶ U.toGrp) : Points U →* Points S where
  toFun z := z.comp (push f)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem pull_apply (f : S.toGrp ⟶ U.toGrp) (z : Points U) (v : Adelic.X S) :
    pull f z (ofAdd v) = z (ofAdd (v ≫ geomTorusMap f)) := rfl

def action (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Γ) : Points S →* Points S where
  toFun z := z.comp (Adelic.latticeAction S σ⁻¹).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem pull_action (f : S.toGrp ⟶ U.toGrp) (σ : Γ) (z : Points U) :
    pull f (action U σ z) = action S σ (pull f z) := by
  refine MonoidHom.ext fun v => ?_
  exact congrArg (fun t => z (ofAdd t)) (EndoscopicTorus.latticeAction_comp f σ⁻¹ v.toAdd)

theorem pull_surjective (f : S.toGrp ⟶ U.toGrp) (hf : IsClosedSubgroup f) :
    Function.Surjective (pull f) := by
  intro t
  refine Langlands.Topology.exists_complex_character_extension (push f) ?_ t
  have hc : IsClosedSubgroup ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) :=
    hf.baseChange _
  have : IsClosedImmersion ((GroupScheme.baseChange (toAlgebraicClosure F)).map f).hom.hom.left := hc
  have : Mono ((GroupScheme.baseChange (toAlgebraicClosure F)).map f).hom.hom :=
    Over.mono_of_mono_left _
  intro x y h
  have he : x.toAdd ≫ geomTorusMap f = y.toAdd ≫ geomTorusMap f := congrArg toAdd h
  exact congrArg ofAdd (congrArg Additive.ofMul (EndoscopicTorus.grp_cancel_mono
    ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) _ _
    (congrArg CommGroupScheme.groupHom he)))

variable (T : EndoscopicTorus L)

private theorem push_exact (v : Adelic.X T.R.T) :
    v ≫ geomTorusMap T.norm = 0 ↔ ∃ u : Adelic.X T.R.V, u ≫ geomTorusMap T.image = v := by
  have : IsClosedImmersion ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.image).hom.hom.left :=
    T.closedImage.baseChange _
  have : Mono ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.image).hom.hom :=
    Over.mono_of_mono_left _
  have hk := T.norm_geom_quotient.2.2.2
  rw [← SubgroupFunctor.range_baseChangeHom] at hk
  constructor
  · intro hv
    obtain ⟨f,hf⟩ := EndoscopicTorus.exists_lift_of_range_le ((GroupScheme.baseChange (toAlgebraicClosure F)).map
      T.image) (CommGroupScheme.groupHom v) (by
        rw [← hk]
        intro U x hx
        obtain ⟨a,rfl⟩ := SubgroupFunctor.mem_range.mp hx
        apply (mem_range_kernelι_iff _ _).mpr
        rw [Category.assoc, ← Grp.comp_hom_hom]
        exact (congrArg (fun g => a ≫ (CommGroupScheme.groupHom g).hom.hom) hv).trans
          (comp_groupHom_zero a))
    exact ⟨Additive.ofMul f,congrArg Additive.ofMul hf⟩
  · rintro ⟨u,rfl⟩
    apply CommGroupScheme.hom_ext_points
    intro U x
    rw [comp_groupHom_zero, comp_groupHom_comp]
    apply (mem_range_kernelι_iff ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm) _).mp
    rw [hk, comp_groupHom_comp]
    exact SubgroupFunctor.mem_range.mpr ⟨_,rfl⟩

/-- The dual of the norm has image exactly the kernel of restriction to `V`. -/
theorem norm_iff (z : Points T.R.T) : (∃ t, pull T.norm t = z) ↔ pull T.image z = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    refine MonoidHom.ext fun u => ?_
    have he := (push_exact T _).mpr ⟨u.toAdd,rfl⟩
    change t (ofAdd ((u.toAdd ≫ geomTorusMap T.image) ≫ geomTorusMap T.norm)) = 1
    rw [he,ofAdd_zero,map_one]
  · intro hz
    have hk : (push T.norm).ker ≤ z.ker := by
      intro v hv
      have he : v.toAdd ≫ geomTorusMap T.norm = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hv)
      obtain ⟨u,hu⟩ := (push_exact T _).mp he
      exact (congrArg (fun t => z (ofAdd t)) hu.symm).trans (DFunLike.congr_fun hz (ofAdd u))
    obtain ⟨t,ht⟩ := Langlands.Topology.exists_complex_character_extension
      (QuotientGroup.kerLift (push T.norm)) (QuotientGroup.kerLift_injective _)
      (QuotientGroup.lift _ z hk)
    exact ⟨t, MonoidHom.ext fun v => DFunLike.congr_fun ht (QuotientGroup.mk v)⟩

theorem pull_comp {R : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : R.toGrp ⟶ S.toGrp) (g : S.toGrp ⟶ U.toGrp) (z : Points U) :
    pull (f ≫ g) z = pull f (pull g z) := by
  refine MonoidHom.ext fun u => congrArg (fun t => z (ofAdd t)) ?_
  change u.toAdd ≫ geomTorusMap (f ≫ g) = (u.toAdd ≫ geomTorusMap f) ≫ geomTorusMap g
  rw [Category.assoc, EndoscopicTorus.geomTorusMap_comp]

/-- Restriction to the simply connected torus is independent of its presentation. -/
theorem sc_iff (z : Points T.R.T) :
    toScDual T.choice z = 1 ↔ pull T.R.r z = 1 := by
  constructor
  · intro h
    refine MonoidHom.ext fun v => ?_
    have hv := DFunLike.congr_fun h (ofAdd (v.toAdd ≫
      (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.hom))
    change z (ofAdd ((v.toAdd ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map
      T.scIsoC.hom) ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map
      T.choice.scToTorus)) = 1 at hv
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_hom_scToTorus] at hv
    exact hv
  · intro h
    refine MonoidHom.ext fun v => ?_
    have hv := DFunLike.congr_fun h (ofAdd (v.toAdd ≫
      (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv))
    change z (ofAdd ((v.toAdd ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map
      T.scIsoC.inv) ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map
      (Additive.ofMul T.R.r))) = 1 at hv
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_inv_r] at hv
    exact hv

/-- The composite of the two restrictions is the dual of `1 - θ`. -/
theorem pull_difference (z : Points T.R.T) :
    pull T.R.v (pull T.image z) = z * (pull T.twistT.hom z)⁻¹ := by
  rw [← pull_comp]
  refine MonoidHom.ext fun v => ?_
  have h : (v.toAdd ≫ geomTorusMap (T.R.v ≫ T.image)) +
      (v.toAdd ≫ geomTorusMap T.twistT.hom) = v.toAdd := by
    apply CommGroupScheme.hom_ext_points
    intro U x
    rw [comp_groupHom_add, comp_groupHom_comp, comp_groupHom_comp]
    exact (congrArg (fun y => y * ((x ≫ (CommGroupScheme.groupHom v.toAdd).hom.hom) ≫
      (CommGroupScheme.groupHom (geomTorusMap T.twistT.hom)).hom.hom))
      (T.difference_geom (x ≫ (CommGroupScheme.groupHom v.toAdd).hom.hom))).trans
      (inv_mul_cancel_right _ _)
  change z (ofAdd (v.toAdd ≫ geomTorusMap (T.R.v ≫ T.image))) =
    z v * (z (ofAdd (v.toAdd ≫ geomTorusMap T.twistT.hom)))⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  rw [← map_mul, ← ofAdd_add, h]
  rfl

theorem norm_adjusted (z u : Points T.R.T) (σ : Γ) :
    (∃ t, pull T.norm t = z * u * (action T.R.T σ z)⁻¹) ↔
      pull T.image z * pull T.image u = action T.R.V σ (pull T.image z) := by
  rw [norm_iff, map_mul, map_mul, ← pull_action]
  have hi : pull T.image (action T.R.T σ z)⁻¹ = (pull T.image (action T.R.T σ z))⁻¹ := rfl
  rw [hi]
  exact @mul_inv_eq_one (Points T.R.V) _ (pull T.image z * pull T.image u)
    (pull T.image (action T.R.T σ z))

theorem restrict_eq_iff (z u : Points T.R.T) :
    pull T.image z = pull T.image u ↔ (∃ t, pull T.norm t = z * u⁻¹) := by
  rw [norm_iff, map_mul]
  exact (@mul_inv_eq_one (Points T.R.V) _ (pull T.image z) (pull T.image u)).symm

end TorusDual

namespace MatrixPairing

open TorusDual

variable [NumberField F] {W : Type u} [Group W]

set_option maxHeartbeats 600000 in
/-- The simultaneous boundary equation in the dual of `[Tsc → V]`. -/
theorem isBoundary_iff (A : EllipticEndoscopy L) (p : W →* Γ)
    (d : Points A.E.torus.R.T) (u : W → Points A.E.torus.R.T) :
    IsBoundary A p d u ↔ ∃ y : Points A.E.torus.R.V,
      pull A.E.torus.R.r d * pull (A.E.torus.R.r ≫ A.E.torus.R.v) y = 1 ∧
      ∀ w, y * pull A.E.torus.image (u w) = action A.E.torus.R.V (p w) y := by
  let T := A.E.torus
  rw [(pull_surjective T.image T.closedImage).exists]
  refine exists_congr fun z : Points T.R.T => and_congr ?_ (forall_congr' fun w => ?_)
  · change toScDual T.choice ((z : Points T.R.T) * d * (pull T.twistT.hom z)⁻¹) = 1 ↔ _
    rw [sc_iff, pull_comp, pull_difference, ← map_mul,
      show (z : Points T.R.T) * d * (pull T.twistT.hom z)⁻¹ =
        d * (z * (pull T.twistT.hom z)⁻¹) by rw [mul_comm z d, mul_assoc]]
  · exact norm_adjusted T z (u w) (p w)

open Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable {A A' : EllipticEndoscopy L} [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}

set_option maxHeartbeats 600000 in
/-- Restriction makes the choice of a representative immaterial. -/
theorem restrict_unique (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x)
    {w : W} {s t : Points A'.E.torus.R.T}
    (hs : Q.IsWeilDifference U x w s) (ht : Q.IsWeilDifference U x w t) :
    pull A'.E.torus.image s = pull A'.E.torus.image t := by
  apply (restrict_eq_iff _ _ _).mpr
  obtain ⟨a,ha'⟩ := P.weilDifference_unique Q hQ ha hs ht
  exact ⟨a,(Q.ambient.model.isDual A'.E.torus.choice).1 ((hQ.norm a).symm.trans ha')⟩

set_option maxHeartbeats 600000 in
/-- The Weil component on the dual of `V` is a crossed homomorphism. -/
theorem restrict_cocycle (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x)
    {u : W → Points A'.E.torus.R.T} (hu : ∀ w, Q.IsWeilDifference U x w (u w)) (v w : W) :
    pull A'.E.torus.image (u (v * w)) =
      pull A'.E.torus.image (u v) * action A'.E.torus.R.V (Q.projection v)
        (pull A'.E.torus.image (u w)) := by
  rw [← pull_action, ← map_mul]
  exact P.restrict_unique Q hQ ha (hu _) (Q.weilDifference_mul (hu v) (hu w))

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
