import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.CriterionGalois
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.GroupScheme.CentralIsogeny.Uniqueness
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange

/-! # Galois descent on a finite lift of the chart -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Adelic GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H K : GroupScheme (Spec (CommRingCat.of F))}

namespace HasseChart

private theorem finite_cancel {k : Type u} [Field k] [IsAlgClosed k]
    {C D L : GroupScheme (Spec (CommRingCat.of k))} (hC : IsConnectedReductive C)
    (q : D ⟶ L) [IsFinite q.hom.hom.left] (a b : C.X ⟶ D.X)
    (h : a ≫ q.hom.hom = b ≫ q.hom.hom) (h₁ : η[C.X] ≫ a = η[C.X] ≫ b) : a = b := by
  have := hC.smooth
  have := hC.connectedSpace
  have : IsReduced C.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ C.X.hom
  have : IsFinite (GroupScheme.kernel q).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme q) inferInstance
  let d := (kernelPointsEquiv q C.X).symm ⟨a / b, by
    change (a / b) ≫ q.hom.hom = 1
    rw [GrpObj.div_comp, h, div_self']⟩
  have hd : d ≫ (kernelι q).hom.hom = a / b :=
    congrArg Subtype.val ((kernelPointsEquiv q C.X).apply_symm_apply _)
  have hone : η[C.X] ≫ d = η[(GroupScheme.kernel q).X] := by
    apply (cancel_mono (kernelι q).hom.hom).mp
    rw [Category.assoc, hd, GrpObj.comp_div, h₁, div_self', IsMonHom.one_hom]
    exact (MonObj.one_eq_one D.X).symm
  apply div_eq_one.mp
  rw [← hd, finiteTargetOverHom_eq_one_algClosed C (GroupScheme.kernel q) d hone, MonObj.one_comp]

variable (e : overClosure G ≅ overClosure H)

omit [NumberField F] in
private theorem geometric_conj (σ : Gal F) (x : Geom G) :
    (geomEquiv G).symm (σ • x) ≫ galConj σ e.hom.hom.hom =
      (geomEquiv H).symm (σ • geomIso e x) := by
  rw [geomEquiv_symm_smul, geomEquiv_symm_smul, geomIso, MulEquiv.trans_apply,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, galConj_fst, rationalConjugate_galPullback_assoc,
      rationalConjugate_fst]
    rfl
  · exact (rationalPoint_snd _ _).trans (rationalPoint_snd _ _).symm

omit [NumberField F] in
private theorem geometric_inner (x : Geom G) (u : Geom H) :
    (geomEquiv G).symm x ≫ e.hom.hom.hom ≫
        ((overClosure H).innerIso ((geomEquiv H).symm u)⁻¹).hom.hom.hom =
      (geomEquiv H).symm (u⁻¹ * geomIso e x * u) := by
  rw [← Category.assoc, comp_innerIso_hom, constantPoint_self, inv_inv,
    map_mul, map_mul, map_inv, geomIso, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  rfl

omit [NumberField F] in
/-- To check descent of a geometric lift it suffices to check the equation
on geometric points after a finite projection. The two candidate morphisms
agree at the identity, and the source is connected and reduced. -/
theorem galConj_eq (hG : IsConnectedReductive G) (hK : IsConnectedReductive K)
    (q : H ⟶ K) [IsFinite q.hom.hom.left] (σ : Gal F) (u : Geom H)
    (hq : ∀ x : Geom G, onPoints q (geomIso e (σ • x)) =
      onPoints q u * onPoints q (σ • geomIso e x) * (onPoints q u)⁻¹) :
    galConj σ e.hom.hom.hom = e.hom.hom.hom ≫
      ((overClosure H).innerIso ((geomEquiv H).symm u)⁻¹).hom.hom.hom := by
  have hGC := hG.baseChange_toAlgebraicClosure
  have := hGC.smooth
  have := hK.baseChange_toAlgebraicClosure.isAffineHom
  have : IsReduced (overClosure G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure G).X.hom
  let Q := (GroupScheme.baseChange (toAlgebraicClosure F)).map q
  have : IsFinite Q.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsFinite) _ q.hom.hom inferInstance
  apply finite_cancel hGC Q
  · apply hom_ext_rationalPoints
    intro w
    obtain ⟨v, rfl⟩ := (geomEquiv G).symm.surjective w
    obtain ⟨x, rfl⟩ := MulAction.surjective σ v
    rw [← Category.assoc, ← Category.assoc, geometric_conj, geometric_inner]
    have heq : onPoints q (σ • geomIso e x) = onPoints q (u⁻¹ * geomIso e (σ • x) * u) := by
      rw [map_mul, map_mul, map_inv, hq]
      group
    have hm := congrArg (geomEquiv K).symm heq
    rw [geomEquiv_symm_onPoints, geomEquiv_symm_onPoints] at hm
    exact hm
  · have h := geometric_conj e σ 1
    rw [smul_one, map_one, map_one, smul_one, map_one] at h
    conv_rhs => rw [← Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
    simpa only [MonObj.one_eq_one] using h

/-- The chart on geometric adeles. -/
def wideIso : WidePoints G ≃* WidePoints H :=
  (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm.trans
    (MulEquiv.trans
      { toFun := fun g => g ≫ e.hom.hom.hom
        invFun := fun g => g ≫ e.inv.hom.hom
        left_inv := by
          intro g
          dsimp only
          rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
        right_inv := by
          intro g
          dsimp only
          rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
        map_mul' := fun g g' => MonObj.mul_comp g g' e.hom.hom.hom }
      (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)))

theorem wideIso_apply (g : WidePoints G) :
    wideIso e g = Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm g ≫
        e.hom.hom.hom) := rfl

theorem wideIso_diagonal (x : Geom G) :
    wideIso e (diagonal G x) = diagonal H (geomIso e x) := by
  obtain ⟨x, rfl⟩ :=
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (AlgebraicClosure F)).surjective x
  rw [wideIso_apply, geomIso_eq_affineBaseChangeEquiv, MulEquiv.symm_apply_apply,
    ← affineBaseChangeEquiv_diagonal, MulEquiv.symm_apply_apply,
    ← affineBaseChangeEquiv_diagonal]
  congr 1

/-- The Galois action of the inner form on all geometric adelic points. -/
theorem wideIso_action (σ : Gal F) (u : Geom H)
    (h : galConj σ e.hom.hom.hom = e.hom.hom.hom ≫
      ((overClosure H).innerIso ((geomEquiv H).symm u)⁻¹).hom.hom.hom) (g : WidePoints G) :
    wideIso e (action G σ g) = diagonal H u * action H σ (wideIso e g) * (diagonal H u)⁻¹ := by
  have hc : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
      ((overClosure H).constantPoint ((geomEquiv H).symm u)⁻¹
        ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))))) =
      (diagonal H u)⁻¹ := by
    rw [← map_inv (geomEquiv H).symm, affineBaseChangeEquiv_constantPoint, map_inv]
  have key : action H σ (wideIso e g) =
      Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          (action G σ g) ≫ galConj σ e.hom.hom.hom) := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left]
    change ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
      (wideIso e g).left = _
    rw [wideIso_apply, Lie.affineBaseChangeEquiv_left, Over.comp_left, Over.comp_left]
    simp only [Category.assoc]
    rw [galConj_fst, reassoc_of% (TwistedInnerForm.specSigma_action σ g)]
  rw [key, h, ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv, hc,
    wideIso_apply]
  group

end HasseChart

end Langlands.Stabilization.TwistedElliptic
