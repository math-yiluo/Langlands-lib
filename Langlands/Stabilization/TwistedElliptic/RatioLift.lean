import Langlands.Stabilization.TwistedElliptic.MarkedRecovery
import Langlands.Stabilization.TwistedElliptic.FixedTateTransportProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof

/-! # Translating a matrix datum by the transported character ratio -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual WeilChain EndoscopicTorus TorusClass TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup S.WeilGroup}
  {b : S.WeilGroup → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  (hp : Q.projection = S.toGalois.toMonoidHom) (K : Level F)
  {e : A.Mark ≅ A'.Mark} {C : A.I.Space ≃ₜ* A'.I.Space}

local notation "D₀" => Q.absoluteLevel S hp K
local notation "f₀" => A'.E.torus.R.r ≫ A'.E.torus.R.v

/-- A representative and full lift of the class of the transported source
character divided by the target character. -/
structure RatioLift (C : A.I.Space ≃ₜ* A'.I.Space) where
  z : cycles Q.projection f₀
  M : FullLift Q.projection A'.E.torus z
  represents : classOf Q.projection f₀ z = ratioClass S Q hp K (A := A) C

theorem exists_ratioLift (C : A.I.Space ≃ₜ* A'.I.Space) :
    Nonempty (RatioLift S Q hp K (A := A) C) := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk_surjective (ratioClass S Q hp K (A := A) C)
  exact ⟨⟨z, FullLift.ofCycle Q.projection A'.E.torus z, hz⟩⟩

private theorem ratio_of_transport (x : A.E.torus.R.ClassH0) (y : A'.E.torus.R.ClassH0)
    (he : C (toPre A.D.torus x) = toPre A'.D.torus y) :
    characterRatio (A := A) (A' := A') C y =
      Circle.toUnits (A.E.character x) / Circle.toUnits (A'.E.character y) := by
  change Circle.toUnits (A.D.character (C.symm (toPre A'.D.torus y)) / A'.E.character y) = _
  rw [← he,C.symm_apply_apply,A.D.descends,map_div]

private theorem source_tateImage (A : EllipticEndoscopy L) (ν : Adelic.X A.E.torus.Usc) :
    ∃ t, Adelic.TateImage A.E.torus.Usc ν t := by
  obtain ⟨e,he,_⟩ := (geometricCharacter A.E.torus.Usc A.E.torus.torusUsc A.D.elliptic).2
  exact ⟨_,(he ν (e (Adelic.coinvariant A.E.torus.Usc (ofAdd ν)))).mp rfl⟩

set_option maxHeartbeats 2400000 in
private theorem transported_fixed (hc : A.I.Transports A'.I (markPoints e) C)
    (l : A.I.Lift A'.I (markPoints e)) {ν : Adelic.X A.E.torus.Usc} {ν' : Adelic.X A'.E.torus.Usc}
    (hν : l.MatchesFixed ν ν') (t : Adelic.First A.E.torus.Usc) (d : Adelic.First A'.E.torus.Usc)
    (ht : Adelic.TateImage A.E.torus.Usc ν t) (hd : Adelic.TateImage A'.E.torus.Usc ν' d) :
    C (toPre A.D.torus (A.E.torus.fromFixed t)) = toPre A'.D.torus (A'.E.torus.fromFixed d) :=
  fixedTateTransport geometricCharacter preCharacter A.I A'.I A.good A'.good
    (markPoints e) C hc l ν ν' hν t d ht hd

theorem characterRatio_fixed (hc : A.I.Transports A'.I (markPoints e) C)
    (l : A.I.Lift A'.I (markPoints e)) {ν : Adelic.X A.E.torus.Usc} {ν' : Adelic.X A'.E.torus.Usc}
    (hν : l.MatchesFixed ν ν') (d : Adelic.First A'.E.torus.Usc)
    (hd : Adelic.TateImage A'.E.torus.Usc ν' d) :
    characterRatio (A := A) (A' := A') C (A'.E.torus.fromFixed d) =
      A.D.κ.val (ofAdd ν) / A'.D.κ.val (ofAdd ν') := by
  obtain ⟨t,ht⟩ := source_tateImage A ν
  have he := transported_fixed hc l hν t d ht hd
  exact (ratio_of_transport (A := A) (A' := A') (C := C) (A.E.torus.fromFixed t)
    (A'.E.torus.fromFixed d) he).trans
    (congrArg₂ (· / ·) (A.D.induces ν t ht).symm (A'.D.induces ν' d hd).symm)

namespace RatioLift

variable {S Q hp K} (R : RatioLift S Q hp K (A := A) C)

/-- The vertex in the twisting matrix uses the inverse of the total-cycle vertex. -/
theorem fixed (hu : SplitsAt A'.E.torus.Usc (D₀).E)
    (hc : A.I.Transports A'.I (markPoints e) C)
    (l : A.I.Lift A'.I (markPoints e)) {ν : Adelic.X A.E.torus.Usc} {ν' : Adelic.X A'.E.torus.Usc}
    (hν : l.MatchesFixed ν ν') :
    pull A'.E.torus.j (pull A'.E.torus.R.r R.M.d) (ofAdd ν') =
      A'.D.κ.val (ofAdd ν') / A.D.κ.val (ofAdd ν) := by
  let D := D₀
  have hv := pairing_vertex Q.projection f₀ R.z (push_fixed A'.E.torus (ofAdd ν'))
  rw [R.represents,pairing_ratioClass] at hv
  obtain ⟨d,hd,he⟩ := transfer_fixedVertex D.E D.c D.hc A'.E.torus A'.D.elliptic
    hu D.hr D.hv Q.projection D.q D.hq (ofAdd ν')
  change characterRatio (A := A) (A' := A') C
    (D.onCycles (fixedVertex A'.E.torus Q.projection (ofAdd ν'))) = _ at hv
  have ht : D.onCycles (fixedVertex A'.E.torus Q.projection (ofAdd ν')) = A'.E.torus.fromFixed d := he
  rw [ht, characterRatio_fixed hc l hν d hd] at hv
  rw [R.M.vertex]
  change (R.z.val.2 (push A'.E.torus.j (ofAdd ν')))⁻¹ = _
  rw [← hv, inv_div]

end RatioLift

theorem arithmeticTests_iff_recovery (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp' : P.projection = Q.projection) :
    P.ArithmeticTests Q D₀ ↔
      ∀ (e : A.Mark ≅ A'.Mark) (C : A.I.Space ≃ₜ* A'.I.Space),
        A.I.Transports A'.I (markPoints e) C → ∀ R : RatioLift S Q hp K (A := A) C,
        ∃ (hb : Cohomologous B.toMatrixLGroup b (Q.translatedCocycle R.M))
          (D : Q.TranslationSection R.M) (x : ComplexGL B.n),
          U.IsEquivalence (Q.translatedDatum R.M hQ hb D) x ∧ P.Aligns Q e x := by
  rw [arithmeticTests_iff_ratioClass S P Q hp K hP hQ agree hp']
  refine forall_congr' fun e => forall_congr' fun C => forall_congr' fun hc => ?_
  constructor
  · intro h R
    exact (P.markedClass_eq_iff_translatedDatum Q R.M hP hQ agree hp' hc).mp
      (h.trans R.represents.symm)
  · intro h
    obtain ⟨R⟩ := exists_ratioLift S Q hp K (A := A) C
    exact ((P.markedClass_eq_iff_translatedDatum Q R.M hP hQ agree hp' hc).mpr
      (h R)).trans R.represents

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
