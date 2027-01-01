import Langlands.Stabilization.TwistedElliptic.CharacterSection
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof

/-! # Transport of character ratios to actual global data -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot WeylPoints Elliptic Elliptic.DualRealization Elliptic.AdelicLocalization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
  TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {Idx : Type*} {V : Idx → Type*} [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]
  {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup S.WeilGroup}
  {b : S.WeilGroup → ComplexGL B.n} {U U' : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group U')
  (hp : Q.projection = S.toGalois.toMonoidHom) {K : Level F}
  (i : ∀ j, V j →ₜ* S.WeilGroup) (ht : SplitsAt A'.E.torus.R.T K)
  (hP : P.AmbientMarking) (hQ : Q.AmbientMarking) (N : Q.NormalSection)
  (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
  (hp' : P.projection = Q.projection)
  {e : A.Mark ≅ A'.Mark} {C : A.I.Space ≃ₜ* A'.I.Space}

local notation "D₀" => Q.characterDatum S hp i ht hQ N
local notation "D" => GlobalEndoscopicDatum.ofDatum P.cocycle U i

/-- Recover the source datum by translation of the reference datum, with the
specified geometric alignment and with the given choice of normal section. -/
def RecoversAt (e : A.Mark ≅ A'.Mark) (χ : Q.localCharacters S hp K i) : Prop :=
  ∃ x, (D).IsEquivalence ((D₀) χ).val x ∧ P.Aligns Q e x

/-- The marked class of the source automatically has trivial ambient class.
Consequently any character representing it satisfies every local test. -/
theorem local_of_markedClass (hc : A.I.Transports A'.I (markPoints e) C)
    (χ : A'.E.torus.R.K)
    (he : P.markedClass Q hP hQ agree hp' hc = Q.absoluteCharacter S hp K χ) :
    χ ∈ Q.localCharacters S hp K i := by
  let R := Q.liftCharacter S hp K χ
  have hb := R.central_iff.mpr (he ▸ P.ambientClass_markedClass Q hP hQ agree hp' hc)
  exact (R.localClass_iff i).mp ⟨Q.translatedCocycle_crossed R.M,fun j => hb.weilPullback (i j)⟩

theorem recoversAt_iff (hc : A.I.Transports A'.I (markPoints e) C)
    (χ : Q.localCharacters S hp K i) :
    P.RecoversAt S Q hp i ht hQ N e χ ↔
      P.markedClass Q hP hQ agree hp' hc = Q.absoluteCharacter S hp K χ.val := by
  let R := Q.liftCharacter S hp K χ.val
  let E := R.sectionOfCharacter ht hQ N
  rw [← R.represents,P.markedClass_eq_iff_realization Q R.M hP hQ agree hp' hc]
  constructor
  · rintro ⟨x,hx,ha⟩
    have hb : Cohomologous B.toMatrixLGroup b (Q.translatedCocycle R.M) :=
      MatrixClasses.trans U.cohomologous (MatrixClasses.cohomologous
        (U := ((D₀) χ).val) (R := D) ⟨x⁻¹,hx.symm⟩)
    exact ⟨P.realizationOfEquivalence Q R.M hQ hb E hx ha⟩
  · rintro ⟨r⟩
    have hb := Q.translatedCocycle_class_iff R.M |>.mpr
      (show ambientClass Q.projection A'.E.torus
        (classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) R.z) = 1 from by
        rw [← (P.markedClass_eq_iff_realization Q R.M hP hQ agree hp' hc).mpr ⟨r⟩]
        exact P.ambientClass_markedClass Q hP hQ agree hp' hc)
    exact ⟨r.x,r.isEquivalence hQ hb E,r.aligns⟩

include hP agree hp' in
theorem recoversAt_unique (hc : A.I.Transports A'.I (markPoints e) C)
    {χ ψ : Q.localCharacters S hp K i}
    (hx : P.RecoversAt S Q hp i ht hQ N e χ) (hy : P.RecoversAt S Q hp i ht hQ N e ψ) :
    χ = ψ := by
  have h := P.recoversAt_iff S Q hp i ht hP hQ N agree hp' hc
  exact Subtype.ext (Q.absoluteCharacter_injective S hp K (((h χ).mp hx).symm.trans ((h ψ).mp hy)))

include hP agree hp' in
/-- The cycle tests are equivalent to realization by the character prescribed
by geometric transport, using one fixed normal section throughout. -/
theorem arithmeticTests_iff_recoversAt :
    P.ArithmeticTests Q (Q.absoluteLevel S hp K) ↔
      ∀ (e : A.Mark ≅ A'.Mark) (C : A.I.Space ≃ₜ* A'.I.Space),
        A.I.Transports A'.I (markPoints e) C →
        ∃ χ : Q.localCharacters S hp K i, χ.val = ratio (A := A) (A' := A') C ∧
          P.RecoversAt S Q hp i ht hQ N e χ := by
  rw [arithmeticTests_iff_ratioClass S P Q hp K hP hQ agree hp']
  refine forall_congr' fun e => forall_congr' fun C => forall_congr' fun hc => ?_
  constructor
  · intro he
    have hm := P.local_of_markedClass S Q hp i hP hQ agree hp' hc
      (ratio (A := A) (A' := A') C) he
    exact ⟨⟨_,hm⟩,rfl,(P.recoversAt_iff S Q hp i ht hP hQ N agree hp' hc _).mpr he⟩
  · rintro ⟨χ,he,hχ⟩
    have h := (P.recoversAt_iff S Q hp i ht hP hQ N agree hp' hc χ).mp hχ
    rw [he] at h
    exact h

/-- At the identity marking the reference datum itself is recovered precisely
by the trivial character. -/
theorem recoversAt_refl_iff (χ : Q.localCharacters S hp K i) :
    Q.RecoversAt S Q hp i ht hQ N (Iso.refl _) χ ↔ χ = 1 := by
  have hw : markPoints (Iso.refl A'.Mark) ∈ A'.I.Weyl := by
    change torusMulAut (Iso.refl A'.Mark) ∈ A'.I.Weyl
    rw [torusMulAut_refl]
    exact A'.I.Weyl.one_mem
  have hc := (endoscopicTransport A'.I A'.good).1 _ hw
  have hr : Q.SectionMatch Q (Iso.refl _) := by
    apply (Q.sectionMatch_iff Q _).mpr
    refine ⟨1,U'.aut.one_mem,fun z => ?_⟩
    change 1 * Q.mark (dualPullback A'.markedChoice A'.markedChoice (𝟙 A'.Mark) z) * 1⁻¹ = _
    rw [one_mul,inv_one,mul_one]
    exact congrArg Q.mark (dualPullback_id A'.markedChoice z)
  rw [Q.recoversAt_iff S Q hp i ht hQ hQ N rfl rfl hc,
    (Q.sectionMatch_iff_markedClass Q hQ hQ rfl rfl hc).mp hr]
  constructor
  · intro h
    exact Subtype.ext (Q.absoluteCharacter_injective S hp K (h.symm.trans (map_one _).symm))
  · rintro rfl
    exact (map_one _).symm

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
