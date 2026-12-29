import Langlands.Stabilization.TwistedElliptic.TranslationChange
import Langlands.Stabilization.StandardModel.MatrixSchemeProof
import Langlands.Stabilization.StandardModel.MatrixSubtorusCentralizerProof
import Langlands.Stabilization.StandardModel.MatrixTorusChart
import Langlands.Stabilization.StandardModel.InfiniteCenter
import Langlands.Stabilization.StandardModel.CentralQuotientReduction

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient StandardModel
open private full_central from Langlands.Stabilization.TwistedElliptic.MarkedBoundary
open private conjugate_translate from Langlands.Stabilization.TwistedElliptic.TranslationChange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W] {A : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {P : MatrixPairing A.E.torus A.M.group U}
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  {M : FullLift P.projection A.E.torus z} {N : FullLift P.projection A.E.torus z'}

local notation "T₀" => A.E.torus
local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v

/-- Equality modulo the centre on twists and modulo the marked torus on lifts
suffices to recover the total class. -/
theorem TranslationChange.class_eq (R : P.TranslationChange M N) (hP : P.AmbientMarking) :
    classOf P.projection f₀ z = classOf P.projection f₀ z' := by
  let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
  let d := R.t * M.d * (pull (T₀).twistT.hom R.t)⁻¹
  let u := fun w => R.t * M.u w * (action (T₀).R.T (P.projection w) R.t)⁻¹
  have hh : relativePair (T₀) d u = relativePair (T₀) N.d N.u := by
    refine Prod.ext (funext fun w => ?_) ?_
    · have hw := conjugate_translate j R.t (M.u w) (N.u w) (action (T₀).R.T (P.projection w) R.t)
        (P.normalLift w) (P.normalLift_action hP w R.t)
      obtain ⟨a,ha⟩ := R.weil w
      apply (restrict_eq_iff (T₀) (u w) (N.u w)).mpr
      refine ⟨a,(P.ambient.model.isDual (T₀).choice).1 ?_⟩
      exact (hP.norm a).symm.trans (ha.trans hw)
    · obtain ⟨c,hc,he⟩ := R.twist
      have hw := conjugate_translate j R.t M.d N.d (pull (T₀).twistT.hom R.t) U.s (hP.twist R.t)
      have hj : j (d * N.d⁻¹) = c := hw.symm.trans (mul_inv_eq_iff_eq_mul.mpr he)
      have hd : pull (T₀).R.r (d * N.d⁻¹) = 1 := (sc_iff (T₀) _).mp
        ((full_central P _).mp (show j (d * N.d⁻¹) ∈ _ by rw [hj]; exact hc))
      rw [map_mul,map_inv (pull (T₀).R.r) N.d] at hd
      exact congrArg Inv.inv (mul_inv_eq_one.mp hd)
  apply classOf_eq P.projection f₀ z z' (y := (pull (T₀).image R.t)⁻¹)
  rw [← M.relative,← N.relative,← hh]
  exact relativePair_change P.projection (T₀) R.t M.d M.u

variable (P M N)

/-- The centralizer of the marking in the translated connected reductive group
is again just the marked torus. -/
theorem translated_centralizer (hP : P.AmbientMarking) (hr : Reductive (P.translatedH N)) :
    P.translatedH N ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range := by
  let C := P.translatedH N ⊓ Subgroup.centralizer (P.mark.range : Set _)
  have hc : neutral C = C := (matrixSubtorusCentralizer matrixScheme _ _ hr
    (CentralQuotientReduction.neutral_idem _) (isMatrixTorus_iff_chart.mp P.maximal.1)
    (P.mark_le_translatedH N hP)).1
  have hf : C ≤ P.fullMark.range := by
    rw [← hP.centralizer]
    exact fun _ hy => ⟨(P.translatedH_le N hy.1).1,hy.2⟩
  have hi : C ≤ B.dual ⊓ Subgroup.centralizer {U.s} := by
    intro y hy
    obtain ⟨hd,hs⟩ := P.translatedH_le N hy.1
    refine ⟨hd,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    have hcomm : y * P.fullMark N.d = P.fullMark N.d * y := by
      obtain ⟨t,rfl⟩ := hf hy
      exact ((Commute.all t N.d).map P.fullMark).eq
    apply mul_left_cancel (a := P.fullMark N.d)
    rw [← mul_assoc,← mul_assoc _ y,← hcomm,mul_assoc y]
    exact hs
  have hu : C ≤ U.dual := by
    intro y hy
    change y ∈ {g | MonoidHom.inl (ComplexGL B.n) W g ∈ U.group}
    rw [U.dual_eq]
    have hm := InfiniteCenter.neutral_mono hi (hc.ge hy)
    change y ∈ (neutral (B.dual ⊓ Subgroup.centralizer {U.s}) : Set _ ) at hm
    rw [Delta.neutral_eq] at hm
    have he : (↑(B.dual ⊓ Subgroup.centralizer {U.s}) : Set (ComplexGL B.n)) =
        {g | g ∈ B.dual ∧ U.s * g = g * U.s} := by
      ext g
      simp only [SetLike.mem_coe,Subgroup.mem_inf,Subgroup.mem_centralizer_iff,
        Set.mem_singleton_iff,forall_eq,Set.mem_ofPred_eq]
    rwa [he] at hm
  refine le_antisymm (fun y hy => (P.mem_mark_iff hP (hf hy)).mpr (hu hy)) ?_
  refine le_inf (P.mark_le_translatedH N hP) ?_
  rintro _ ⟨t,rfl⟩
  exact Subgroup.mem_centralizer_iff.mpr fun _ h => by
    obtain ⟨a,rfl⟩ := h
    exact ((Commute.all a t).map P.mark).eq


/-- Recover a change of full coordinates from an equivalence fixing the marking. -/
def changeOfEquivalence (hP : P.AmbientMarking) (hr : Reductive (P.translatedH N))
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
    (hc' : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle N))
    (D : P.TranslationSection M) (E : P.TranslationSection N) (t : Points (T₀).R.T)
    (he : (P.translatedDatum M hP hc D).IsEquivalence (P.translatedDatum N hP hc' E)
      (P.fullMark t)) : P.TranslationChange M N where
  t := t
  twist := he.2.2
  weil w := by
    have hm : (P.translatedWeil M w,w) ∈ (P.translatedDatum M hP hc D).group := by
      rw [P.mem_translatedDatum]
      change P.translatedWeil M w * (P.translatedWeil M w)⁻¹ ∈ P.translatedH M
      rw [mul_inv_cancel]
      exact (P.translatedH M).one_mem
    have hn : (P.fullMark t * P.translatedWeil M w * (P.fullMark t)⁻¹,w) ∈
        (P.translatedDatum N hP hc' E).group := by
      rw [← he.2.1,Subgroup.mem_pointwise_smul_iff_inv_smul_mem,← map_inv ConjAct.toConjAct,
        ConjAct.toConjAct_smul]
      simp only [MonoidHom.inl_apply,Prod.mul_def,Prod.fst_inv,Prod.snd_inv,inv_inv,inv_one,
        one_mul,mul_one]
      rw [mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]
      exact hm
    have hf : P.fullMark t * P.translatedWeil M w * (P.fullMark t)⁻¹ *
        (P.translatedWeil N w)⁻¹ ∈ P.fullMark.range := by
      let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
      exact ⟨_,(conjugate_translate j t (M.u w) (N.u w) (action (T₀).R.T (P.projection w) t)
        (P.normalLift w) (P.normalLift_action hP w t)).symm⟩
    rw [← hP.centralizer] at hf
    rw [← P.translated_centralizer N hP hr]
    exact ⟨(P.mem_translatedDatum N hP hc' E _).mp hn,hf.2⟩

/-- Faithfulness of translation up to equivalences fixing the marking pointwise. -/
theorem translatedDatum_equivalence_iff (hP : P.AmbientMarking) (hr : Reductive (P.translatedH N))
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
    (hc' : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle N))
    (D : P.TranslationSection M) (E : P.TranslationSection N) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (P.translatedDatum M hP hc D).IsEquivalence (P.translatedDatum N hP hc' E) x) ↔
      classOf P.projection f₀ z = classOf P.projection f₀ z' := by
  constructor
  · rintro ⟨x,hx,he⟩
    have h : x ∈ P.fullMark.range := hP.centralizer ▸ (show x ∈ B.dual ⊓
      Subgroup.centralizer (P.mark.range : Set _) from ⟨he.1,hx⟩)
    obtain ⟨t,rfl⟩ := h
    exact (P.changeOfEquivalence M N hP hr hc hc' D E t he).class_eq hP
  · intro he
    obtain ⟨R⟩ := P.exists_translationChange M N hP he
    have h : P.fullMark R.t ∈ B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) := by
      rw [hP.centralizer]
      exact ⟨_,rfl⟩
    exact ⟨_,h.2,R.isEquivalence hP hc hc' D E⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
