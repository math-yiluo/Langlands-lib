import Langlands.Stabilization.TwistedElliptic.MarkedRecovery

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient
open private full_central equivalence_of_lifts from Langlands.Stabilization.TwistedElliptic.MarkedBoundary
open private torus_mem from Langlands.Stabilization.TwistedElliptic.MarkedTranslate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W] {A : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (N : FullLift P.projection A.E.torus z')

local notation "T₀" => A.E.torus
local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v

/-- A single full torus element comparing two translations, modulo the centre
on the twist and modulo the marked torus on the Weil lifts. -/
structure TranslationChange where
  t : Points A.E.torus.R.T
  twist : ∃ c ∈ center B.toMatrixLGroup,
    P.fullMark t * P.translatedS M * (P.fullMark t)⁻¹ = c * P.translatedS N
  weil : ∀ w, P.fullMark t * P.translatedWeil M w * (P.fullMark t)⁻¹ *
    (P.translatedWeil N w)⁻¹ ∈ P.mark.range

private theorem conjugate_translate {G D : Type*} [CommGroup G] [Group D]
    (j : G →* D) (t a a' r : G) (s : D) (h : s * j t * s⁻¹ = j r) :
    j t * (j a * s) * (j t)⁻¹ * (j a' * s)⁻¹ = j (t * a * r⁻¹ * a'⁻¹) := by
  rw [map_mul,map_mul,map_mul,map_inv j r,map_inv j a',← h]
  group

theorem exists_translationChange (hP : P.AmbientMarking)
    (he : classOf P.projection f₀ z = classOf P.projection f₀ z') :
    Nonempty (P.TranslationChange M N) := by
  obtain ⟨t,ht⟩ := change_of_class_eq N M.relative.symm he
  let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
  refine ⟨⟨t,?_,fun w => ?_⟩⟩
  · let d := t * M.d * (pull (T₀).twistT.hom t)⁻¹
    have hd : pull (T₀).R.r d = pull (T₀).R.r N.d := inv_inj.mp (congrArg Prod.snd ht.symm)
    have hc : j (d * N.d⁻¹) ∈ center B.toMatrixLGroup := by
      apply (full_central P _).mpr
      apply (sc_iff (T₀) (d * N.d⁻¹)).mpr
      rw [map_mul,map_inv (pull (T₀).R.r) N.d,hd,mul_inv_cancel (pull (T₀).R.r N.d)]
    exact ⟨_,hc,mul_inv_eq_iff_eq_mul.mp
      (conjugate_translate j t M.d N.d (pull (T₀).twistT.hom t) U.s (hP.twist t))⟩
  · let u := t * M.u w * (action (T₀).R.T (P.projection w) t)⁻¹
    have hu : pull (T₀).image u = pull (T₀).image (N.u w) :=
      congrFun (congrArg Prod.fst ht.symm) w
    obtain ⟨q,hq⟩ := (restrict_eq_iff (T₀) u (N.u w)).mp hu
    have hw := conjugate_translate j t (M.u w) (N.u w) (action (T₀).R.T (P.projection w) t)
      (P.normalLift w) (P.normalLift_action hP w t)
    exact ⟨q,(hP.norm q).trans ((congrArg j hq).trans hw.symm)⟩

namespace TranslationChange

variable {P M N} (R : P.TranslationChange M N)

theorem conj_mem {y : ComplexGL B.n} (hy : y ∈ P.translatedH M) :
    P.fullMark R.t * y * (P.fullMark R.t)⁻¹ ∈ P.translatedH N := by
  let x := P.fullMark R.t
  have hx : x ∈ B.dual := torus_mem P R.t
  let k := fun a => x * a * x⁻¹
  have hk : Continuous k := (continuous_const.mul continuous_id).mul continuous_const
  have hconn : IsPreconnected (P.translatedH M : Set (ComplexGL B.n)) := by
    rw [translatedH,Delta.neutral_eq]
    exact isPreconnected_connectedComponentIn
  change k y ∈ (P.translatedH N : Set _)
  rw [translatedH,Delta.neutral_eq]
  refine (hconn.image k hk.continuousOn).subset_connectedComponentIn
    ⟨1,(P.translatedH M).one_mem,by simp [k]⟩ ?_ (Set.mem_image_of_mem _ hy)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨had,has⟩ := P.translatedH_le M ha
  have hd : k a ∈ B.dual := B.dual.mul_mem (B.dual.mul_mem hx had) (B.dual.inv_mem hx)
  obtain ⟨c,hc,he⟩ := R.twist
  have hcomm : k a * c = c * k a := Subgroup.mem_centralizer_iff.mp hc.2 _ hd
  refine ⟨hd,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ rfl
  apply mul_left_cancel (a := c)
  change x * P.translatedS M * x⁻¹ = c * P.translatedS N at he
  calc
    _ = x * (P.translatedS M * a) * x⁻¹ := by rw [← mul_assoc,← he]; dsimp [k]; group
    _ = k a * (c * P.translatedS N) := by rw [has,← he]; dsimp [k]; group
    _ = _ := by rw [← mul_assoc,hcomm,mul_assoc]

/-- Transport the continuous section along the change of representatives. -/
def transport (hP : P.AmbientMarking) (D : P.TranslationSection M) : P.TranslationSection N where
  c := {
    toMonoidHom := (MulAut.conj (P.fullMark R.t)).toMonoidHom.comp D.c.toMonoidHom
    continuous_toFun := (continuous_const.mul D.c.continuous).mul continuous_const }
  correct w := by
    have h := (P.translatedH N).mul_mem (R.conj_mem (D.correct w))
      (P.mark_le_translatedH N hP (R.weil w))
    change P.fullMark R.t * D.c w * (P.fullMark R.t)⁻¹ * (P.translatedWeil N w)⁻¹ ∈ _
    convert h using 1
    group

theorem isEquivalence (hP : P.AmbientMarking)
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
    (hc' : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle N))
    (D : P.TranslationSection M) (E : P.TranslationSection N) :
    (P.translatedDatum M hP hc D).IsEquivalence (P.translatedDatum N hP hc' E) (P.fullMark R.t) := by
  refine equivalence_of_lifts (torus_mem P R.t) R.twist (fun w => ?_)
  refine ⟨P.translatedWeil M w,(P.mem_translatedDatum M hP hc D _).mpr ?_,
    (P.mem_translatedDatum N hP hc' E _).mpr (P.mark_le_translatedH N hP (R.weil w))⟩
  exact (mul_inv_cancel (P.translatedWeil M w)).symm ▸ (P.translatedH M).one_mem

end TranslationChange

/-- Existence of a continuous splitting depends only on the cohomology class. -/
theorem translationSection_iff (hP : P.AmbientMarking)
    (he : classOf P.projection f₀ z = classOf P.projection f₀ z') :
    Nonempty (P.TranslationSection M) ↔ Nonempty (P.TranslationSection N) := by
  obtain ⟨R⟩ := P.exists_translationChange M N hP he
  obtain ⟨R'⟩ := P.exists_translationChange N M hP he.symm
  exact ⟨Nonempty.map (R.transport hP),Nonempty.map (R'.transport hP)⟩

/-- A translated datum is well defined up to equivalence for any full lift
of the given total class, with an explicit choice of continuous splitting. -/
theorem translatedDatum_of_class_eq (hP : P.AmbientMarking)
    (he : classOf P.projection f₀ z = classOf P.projection f₀ z')
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M)) (D : P.TranslationSection M) :
    ∃ (hc' : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle N)) (E : P.TranslationSection N),
      (P.translatedDatum M hP hc D).Equivalent (P.translatedDatum N hP hc' E) := by
  obtain ⟨R⟩ := P.exists_translationChange M N hP he
  have hc' := MatrixClasses.trans hc ((P.translatedCocycle_compare M N).mpr
    (congrArg (ambientClass P.projection (T₀)) he))
  exact ⟨hc',R.transport hP D,_,R.isEquivalence hP hc hc' D (R.transport hP D)⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
