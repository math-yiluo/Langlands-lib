import Langlands.Stabilization.TwistedElliptic.MarkedResidual
import Langlands.Stabilization.TwistedElliptic.RatioTwist

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual EndoscopicTorus TorusClass TorusClass.AtLevel
open _root_.Langlands.Global
open private vertex_comparison from Langlands.Stabilization.TwistedElliptic.MarkedRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L}

local notation "T₀" => A'.E.torus
local notation "f₀" => A'.E.torus.R.r ≫ A'.E.torus.R.v

section

variable {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [BaireSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {z : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)}
  (M : FullLift Q.projection A'.E.torus z)
  {e : A.Mark ≅ A'.Mark} {C : A.I.Space ≃ₜ* A'.I.Space}
  {x : ComplexGL B.n} {d : TorusDual.Points A'.E.torus.R.T} {u : W → TorusDual.Points A'.E.torus.R.T}

/-- For a twist already aligned modulo the centre, the remaining discrepancy
is a continuous crossed homomorphism in the dual kernel. -/
def residualDifference (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    (hs : ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M) :
    residualCycles Q.projection f₀ := by
  let a : cycles Q.projection f₀ :=
    ⟨relativePair T₀ d u, P.continuous_relative_cycle Q hQ hx ha hd hu⟩
  have he := (vertex_comparison Q M hd).mpr hs
  rw [M.vertex,inv_inv z.val.2] at he
  refine ⟨a⁻¹ * z,?_⟩
  change a.val.2⁻¹ * z.val.2 = 1
  exact inv_mul_eq_one.mpr he.symm

theorem residualDifference_class (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed (T₀).choice = Q.fullMark) (hp : P.projection = Q.projection)
    (hc : A.I.Transports A'.I (markPoints e) C) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    (hs : ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M) :
    residualMap Q.projection f₀ (P.residualDifference Q M hQ hx ha hd hu hs) =
      (P.markedClass Q hP hQ agree hp hc)⁻¹ * classOf Q.projection f₀ z := by
  rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu,obstruction,← map_inv,← map_mul]
  rfl

theorem markedClass_eq_iff_residual (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed (T₀).choice = Q.fullMark) (hp : P.projection = Q.projection)
    (hc : A.I.Transports A'.I (markPoints e) C) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    (hs : ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M) :
    P.markedClass Q hP hQ agree hp hc = classOf Q.projection f₀ z ↔
      ∃ t ∈ (pull f₀).ker, ∀ w,
        (pull (T₀).image (u w))⁻¹ * pull (T₀).image (M.u w) =
          t⁻¹ * action (T₀).R.V (Q.projection w) t := by
  rw [← inv_mul_eq_one,← P.residualDifference_class Q M hP hQ agree hp hc hx ha hd hu hs,
    residualMap_eq_one]
  refine exists_congr fun t => and_congr_right fun _ => forall_congr' fun w => ?_
  rw [M.weil]
  rfl

theorem fixedRestriction_markedClass (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed (T₀).choice = Q.fullMark) (hp : P.projection = Q.projection)
    (hc : A.I.Transports A'.I (markPoints e) C) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) :
    fixedRestriction Q.projection T₀ (P.markedClass Q hP hQ agree hp hc) =
      pull (T₀).j (pull (T₀).R.r d)⁻¹ := by
  obtain ⟨_,_,_,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
  rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu,obstruction,fixedRestriction_classOf]
  rfl

end

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  (hp : Q.projection = S.toGalois.toMonoidHom) (K : Level F)

/-- For a surjective integral differential, the arithmetic test at every transport
reduces to comparing the relative twisting matrix on fixed cocharacters. -/
theorem arithmeticTests_iff_geometric (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed (T₀).choice = Q.fullMark) (hp' : P.projection = Q.projection)
    (hs : Function.Surjective (push f₀)) :
    P.ArithmeticTests Q (Q.absoluteLevel S hp K) ↔
      ∀ (e : A.Mark ≅ A'.Mark) (C : A.I.Space ≃ₜ* A'.I.Space),
        A.I.Transports A'.I (markPoints e) C → ∃ (l : A.I.Lift A'.I (markPoints e))
          (x : ComplexGL B.n), x ∈ B.dual ∧ P.Aligns Q e x ∧ ∃ d,
          Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹ ∧
          ∀ ν', pull (T₀).j (pull (T₀).R.r d)⁻¹ (ofAdd ν') = geometricRatio l A'.geometric ν' := by
  rw [arithmeticTests_iff_ratioClass S P Q hp K hP hQ agree hp']
  refine forall_congr' fun e => forall_congr' fun C => forall_congr' fun hc => ?_
  constructor
  · intro he
    obtain ⟨l⟩ := hc.2.1
    obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree l
    obtain ⟨d,hd⟩ := P.twistDifference_mem Q hQ hx ha
    refine ⟨l,x,hx,ha,d,hd,fun ν' => ?_⟩
    rw [← P.fixedRestriction_markedClass Q hP hQ agree hp' hc hx ha hd,he,
      ratioClass_fixed S Q hp K hc l]
  · rintro ⟨l,x,hx,ha,d,hd,he⟩
    apply fixedRestriction_injective Q.projection T₀ Q.continuous hs
    rw [P.fixedRestriction_markedClass Q hP hQ agree hp' hc hx ha hd]
    refine MonoidHom.ext fun y => ?_
    exact (he y.toAdd).trans (ratioClass_fixed S Q hp K hc l y.toAdd).symm

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
