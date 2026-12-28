import Langlands.Stabilization.TwistedElliptic.WeilTests
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof

/-! # Arithmetic tests for equivalence of marked elliptic data -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual WeilChain EndoscopicTorus TorusClass.AtLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L} {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- Pull both characters back to the resolution of the second torus. -/
def characterRatio (C : A.I.Space ≃ₜ* A'.I.Space) : A'.E.torus.R.ClassH0 →* ℂˣ :=
  Circle.toUnits.comp
    ((A.D.character.toMonoidHom.comp
      (C.symm.toMulEquiv.toMonoidHom.comp (toPre A'.D.torus))) / A'.E.character.toMonoidHom)

theorem characterRatio_eq_one (ha : PreCharacterStatement.{0}) (C : A.I.Space ≃ₜ* A'.I.Space) :
    characterRatio (A := A) (A' := A') C = 1 ↔ ∀ z, A'.D.character (C z) = A.D.character z := by
  have he (t : A'.E.torus.R.ClassH0) :
      characterRatio (A := A) (A' := A') C t = 1 ↔
        A.D.character (C.symm (toPre A'.D.torus t)) = A'.D.character (toPre A'.D.torus t) := by
    rw [A'.D.descends]
    change Circle.toUnits (_ / _) = 1 ↔ _
    rw [map_div, div_eq_one]
    exact ⟨fun h => Subtype.ext (congrArg Units.val h),fun h => congrArg Circle.toUnits h⟩
  constructor
  · intro h z
    obtain ⟨t,ht⟩ := toPre_surjective A'.D.torus adelicCoefficient
      (ha _ A'.D.torus.torus A'.D.anisotropic).1 (C z)
    have e := (he t).mp (DFunLike.congr_fun h t)
    rw [ht, C.symm_apply_apply] at e
    exact e.symm
  · intro h
    refine MonoidHom.ext fun t => (he t).mpr ?_
    have e := h (C.symm (toPre A'.D.torus t))
    rw [C.apply_symm_apply] at e
    exact e.symm

/-- A common arithmetic extension at a splitting level for the target resolution. -/
structure ArithmeticLevel where
  E : Level F
  c : RelativeIdeleCocycle F E
  hc : c.cohomologyClass = arithmeticClasses F E
  q : W →* c.Extension
  hq : ∀ w, (q w).right = resE F E (Q.projection w)
  onto : Function.Surjective q
  hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj A'.E.torus.R.Tsc).toGrp
  hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj A'.E.torus.R.V).toGrp

namespace ArithmeticLevel

variable {Q} (D : Q.ArithmeticLevel)

local notation "f₀" => A'.E.torus.R.r ≫ A'.E.torus.R.v

def sectionMap (g : Gal(D.E/F)) : W := (D.onto (D.c.sectionMap g)).choose

theorem sectionMap_spec (g : Gal(D.E/F)) : D.q (D.sectionMap g) = D.c.sectionMap g :=
  (D.onto (D.c.sectionMap g)).choose_spec

theorem rightInverse : Function.RightInverse D.sectionMap ((resE F D.E).comp Q.projection) := by
  intro g
  refine (D.hq _).symm.trans ?_
  rw [D.sectionMap_spec]
  rfl

def onCycles : ChainCycles Q.projection f₀ →* A'.E.torus.R.ClassH0 :=
  transfer D.E D.c Q.projection D.q D.hq A'.E.torus A'.D.elliptic D.hr D.hv

theorem onto_classes : Function.Surjective D.onCycles :=
  transfer_surjective D.E D.c D.hc Q.projection D.q D.hq D.onto
    A'.E.torus A'.D.elliptic D.hr D.hv

def kernelBar (w : W) (hw : resE F D.E (Q.projection w) = 1) (x : Lattice A'.E.torus.R.V) :
    ChainCycles Q.projection f₀ :=
  ⟨bar w x, bar_cycle Q.projection f₀ w (rightAction_kernel D.E D.hv Q.projection w hw x)⟩

/-- Compute the two tests directly from torus coordinates of the matrix differences. -/
def Tests (C : A.I.Space ≃ₜ* A'.I.Space) (d : Points A'.E.torus.R.T)
    (u : W → Points A'.E.torus.R.T) : Prop :=
  (∀ w (hw : resE F D.E (Q.projection w) = 1) x,
    u w (push A'.E.torus.image x) =
      characterRatio (A := A) (A' := A') C (D.onCycles (D.kernelBar w hw x))) ∧
  ∀ z : sectionCycles Q.projection f₀ D.sectionMap,
    let t := liftSection Q.projection f₀ D.sectionMap z
    evaluate (fun w => pull A'.E.torus.image (u w)) (pull A'.E.torus.R.r d)⁻¹ t.val =
      characterRatio (A := A) (A' := A') C (D.onCycles t)

variable [IsTopologicalGroup W] [BaireSpace W]
  {e : A.Mark ≅ A'.Mark} {x : ComplexGL B.n} {C : A.I.Space ≃ₜ* A'.I.Space}
  {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}

theorem tests_iff (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) (hc : A.I.Transports A'.I (markPoints e) C)
    (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    D.Tests (A := A) C d u ↔
      TorusDual.pairing Q.projection f₀ (P.markedClass Q hP hQ agree hp hc) =
        (characterRatio (A := A) (A' := A') C).comp D.onCycles := by
  rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu]
  refine Iff.trans ?_ (pairing_transfer_iff D.E Q.projection D.c D.q D.hq
    A'.E.torus A'.D.elliptic D.hr D.hv Q.continuous D.sectionMap D.rightInverse _ _).symm
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun w => forall_congr' fun hw => forall_congr' fun y => ?_
  let a : cycles Q.projection f₀ :=
    ⟨relativePair A'.E.torus d u, P.continuous_relative_cycle Q hQ hx ha hd hu⟩
  have he := pairing_bar Q.projection f₀ a w (rightAction_kernel D.E D.hv Q.projection w hw y)
  exact (iff_of_eq (congrArg (· = characterRatio (A := A) (A' := A') C
    (D.onCycles (D.kernelBar w hw y))) he.symm))

end ArithmeticLevel

variable [IsTopologicalGroup W] [BaireSpace W]

/-- At each geometric transport, one alignment and one system of representatives
on which the two character identities hold. -/
def ArithmeticTests (D : Q.ArithmeticLevel) : Prop :=
  ∀ (e : A.Mark ≅ A'.Mark) (C : A.I.Space ≃ₜ* A'.I.Space),
    A.I.Transports A'.I (markPoints e) C →
    ∃ x ∈ B.dual, P.Aligns Q e x ∧ ∃ d u,
      Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹ ∧
      (∀ w, Q.IsWeilDifference U x w (u w)) ∧ D.Tests (A := A) C d u

variable (D : Q.ArithmeticLevel) (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
  (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
  (hp : P.projection = Q.projection)

include hP hQ agree hp in
theorem arithmeticTests_iff :
    P.ArithmeticTests Q D ↔
      ∀ (e : A.Mark ≅ A'.Mark) C (hc : A.I.Transports A'.I (markPoints e) C),
        TorusDual.pairing Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)
          (P.markedClass Q hP hQ agree hp hc) =
          (characterRatio (A := A) (A' := A') C).comp D.onCycles := by
  constructor
  · intro h e C hc
    obtain ⟨x,hx,ha,d,u,hd,hu,ht⟩ := h e C hc
    exact (D.tests_iff P hP hQ agree hp hc hx ha hd hu).mp ht
  · intro h e C hc
    obtain ⟨a⟩ := hc.2.1
    obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree a
    obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
    exact ⟨x,hx,ha,d,u,hd,hu,(D.tests_iff P hP hQ agree hp hc hx ha hd hu).mpr (h e C hc)⟩

include hP hQ agree hp in
theorem characterComparison_of_tests (ht : A.I.Functorial A'.I)
    (ha : PreCharacterStatement.{0}) (h : P.ArithmeticTests Q D) :
    P.CharacterComparison Q := by
  apply (P.characterComparison_iff_markedClass Q hP hQ agree hp ht).mpr
  intro e C hc
  have he := (P.arithmeticTests_iff Q D hP hQ agree hp).mp h e C hc
  rw [← characterRatio_eq_one (A := A) (A' := A') ha C]
  constructor
  · intro hχ
    apply pairing_injective Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)
    rw [he,hχ,map_one]
    rfl
  · intro hz
    rw [hz,map_one] at he
    refine MonoidHom.ext fun t => ?_
    obtain ⟨z,rfl⟩ := D.onto_classes t
    exact DFunLike.congr_fun he.symm z

include hP hQ agree hp in
theorem equivalent_of_tests (ht : A.I.Functorial A'.I)
    (ha : PreCharacterStatement.{0}) (h : P.ArithmeticTests Q D) :
    A.Equivalent A' ↔ U.Equivalent V :=
  P.equivalent Q (P.characterComparison_of_tests Q D hP hQ agree hp ht ha h)

include hP in
theorem outerIndex_of_tests (D₀ : P.ArithmeticLevel) (ht : A.I.Functorial A.I)
    (ha : PreCharacterStatement.{0}) (h : P.ArithmeticTests P D₀) :
    A.outerIndex = Nat.card U.Out :=
  P.outerIndex (P.characterComparison_of_tests P D₀ hP hP rfl rfl ht ha h)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
