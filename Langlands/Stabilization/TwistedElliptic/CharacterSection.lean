import Langlands.Stabilization.TwistedElliptic.NormalSection
import Langlands.Stabilization.TwistedElliptic.BarExtension
import Langlands.Stabilization.TwistedElliptic.TranslationReductive

/-! # Elliptic matrix data from characters at a common splitting level -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization Elliptic.AdelicLocalization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
  TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {Idx : Type*} {V : Idx → Type*}
  [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)]
  {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (hp : P.projection = S.toGalois.toMonoidHom)
  {K : Level F} (i : ∀ j, V j →ₜ* S.WeilGroup)

local notation "T₀" => A.E.torus
local notation "D₀" => P.absoluteLevel S hp K

/-- An auxiliary splitting level for the ambient torus above any prescribed level. -/
def characterLevel (A : EllipticEndoscopy L) (J : Level F) :
    {K : Level F // J ≤ K ∧ SplitsAt A.E.torus.R.T K} :=
  let h := split_both A.E.torus.R.maxT.1 A.E.torus.R.torusV J
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩

theorem splits_absoluteLevel (ht : SplitsAt (T₀).R.T K) : SplitsAt (T₀).R.T (D₀).E := by
  let E := (D₀).E
  have he := (FiniteGaloisIntermediateField.le_iff _ _).mp (P.le_absoluteLevel S hp K)
  let : Algebra K E := (IntermediateField.inclusion he).toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsSplitTorus.baseChange_fieldTower F K E (T₀).R.T.toGrp ht

namespace CharacterLift

variable {S P hp} {χ : A.E.torus.R.K} (R : CharacterLift S P hp K χ)
  (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking)

/-- Choose a continuous crossed lift of the Weil coordinate of this representative. -/
def crossedLift : WeilLift P.projection T₀ R.z :=
  (weilLift_characterClass (D₀).E S P.projection hp T₀ A.D.elliptic
    (P.splits_absoluteLevel S hp ht) (D₀).hr (D₀).hv χ R.z R.represents).some

/-- Translate a single normal section by a character, with arbitrary pointwise full lift. -/
def sectionOfCharacter (C : P.NormalSection) : P.TranslationSection R.M :=
  P.sectionOfNormal R.M hP (R.crossedLift ht) C

include ht hP in
theorem section_iff (h : P.translatedH R.M = P.mark.range) :
    Nonempty (P.TranslationSection R.M) ↔ Nonempty P.NormalSection :=
  P.translationSection_iff_normal R.M hP (R.crossedLift ht) h

end CharacterLift

variable (ht : SplitsAt A.E.torus.R.T K) (hP : P.AmbientMarking) (C : P.NormalSection)

/-- Each character preserving the local central classes gives an elliptic global datum. -/
def characterDatum (χ : P.localCharacters S hp K i) :
    {Y : GlobalEndoscopicDatum B b i // Y.datum.IsElliptic} := by
  let R := P.liftCharacter S hp K χ.val
  let D := R.sectionOfCharacter ht hP C
  exact ⟨R.globalDatum i hP P.cocycle χ.property D,R.isElliptic i hP χ.property D⟩

/-- Equivalence fixing the marking pointwise detects the character independently
of the chosen normal sections. -/
theorem characterDatum_marked_iff (C' : P.NormalSection) (χ ψ : P.localCharacters S hp K i) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (P.characterDatum S hp i ht hP C χ).val.IsEquivalence
        (P.characterDatum S hp i ht hP C' ψ).val x) ↔ χ = ψ := by
  let R := P.liftCharacter S hp K χ.val
  let R' := P.liftCharacter S hp K ψ.val
  exact (R.marked_iff i R' hP χ.property ψ.property (R.sectionOfCharacter ht hP C)
    (R'.sectionOfCharacter ht hP C')).trans Subtype.val_injective.eq_iff

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
