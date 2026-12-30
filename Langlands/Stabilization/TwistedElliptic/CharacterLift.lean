import Langlands.Stabilization.TwistedElliptic.RatioTwist
import Langlands.Stabilization.TwistedElliptic.TranslationFaithful
import Langlands.Stabilization.TwistedElliptic.ToralSection

/-! # Translating a marked matrix datum by a single endoscopic character -/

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
  {A : EllipticEndoscopy L} {B : TwistedMatrixLGroup S.WeilGroup}
  {b b' : S.WeilGroup → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  (hp : P.projection = S.toGalois.toMonoidHom) (K : Level F)

open Coefficient StandardModel

local notation "D₀" => P.absoluteLevel S hp K
local notation "T₀" => A.E.torus
local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v

/-- The absolute class on the marked torus, at a level splitting the two terms. -/
def absoluteCharacter : (T₀).R.K →* H1 P.projection f₀ :=
  characterClass S (D₀).E P.projection hp T₀ A.D.elliptic (D₀).hr (D₀).hv

theorem absoluteCharacter_injective : Function.Injective (P.absoluteCharacter S hp K) :=
  characterClass_injective S (D₀).E P.projection hp T₀ A.D.elliptic (D₀).hr (D₀).hv

/-- Choice of a total cocycle and full torus lifts representing one character. -/
structure CharacterLift (χ : (T₀).R.K) where
  z : cycles P.projection f₀
  M : FullLift P.projection T₀ z
  represents : classOf P.projection f₀ z = P.absoluteCharacter S hp K χ

def liftCharacter (χ : (T₀).R.K) : CharacterLift S P hp K χ :=
  let h := QuotientGroup.mk_surjective (P.absoluteCharacter S hp K χ)
  ⟨h.choose, FullLift.ofCycle P.projection T₀ h.choose, h.choose_spec⟩

namespace CharacterLift

variable {S P hp K} {χ ψ : A.E.torus.R.K} (R : CharacterLift S P hp K χ)
  (R' : CharacterLift S P hp K ψ)

/-- The multiplier on the twisting matrix restricts to the inverse geometric point. -/
theorem fixed {κ : (T₀).DualPoint} (hi : (EndoscopicPair.mk T₀ χ).Induces κ) :
    pull (T₀).j (pull (T₀).R.r R.M.d) = κ.val⁻¹ := by
  rw [R.M.vertex, map_inv (pull (T₀).j) R.z.val.2]
  exact congrArg Inv.inv (characterClass_restrict (D₀).E S ⟨T₀, χ⟩ A.D.elliptic
    ((T₀).splitsAt_fixed (D₀).E (D₀).hr) (D₀).hr (D₀).hv hi P.projection hp R.z R.represents)

theorem fixed_kappaBar : pull (T₀).j (pull (T₀).R.r R.M.d) =
    ((EndoscopicPair.mk T₀ χ).kappaBar geometricCharacter A.D.elliptic).val⁻¹ :=
  R.fixed (((EndoscopicPair.mk T₀ χ).induces_iff geometricCharacter A.D.elliptic _).mpr rfl)

/-- In the ambient complex the multiplier from the original to the translated
cocycle represents the inverse of the restricted character class. -/
theorem multiplier_class :
    classOf P.projection (T₀).R.r (R.M.centralCycle P.continuous) =
      (ambientClass P.projection T₀ (P.absoluteCharacter S hp K χ))⁻¹ := by
  rw [← R.represents, R.M.ambientClass_eq P.continuous]

/-- Translation preserves the central class exactly when the ambient restriction is trivial. -/
theorem central_iff : Cohomologous B.toMatrixLGroup b (P.translatedCocycle R.M) ↔
    ambientClass P.projection T₀ (P.absoluteCharacter S hp K χ) = 1 := by
  rw [P.translatedCocycle_class_iff R.M, R.represents]

theorem compare_iff :
    Cohomologous B.toMatrixLGroup (P.translatedCocycle R.M) (P.translatedCocycle R'.M) ↔
      ambientClass P.projection T₀ (P.absoluteCharacter S hp K χ) =
      ambientClass P.projection T₀ (P.absoluteCharacter S hp K ψ) := by
  rw [P.translatedCocycle_compare R.M R'.M, R.represents, R'.represents]

/-- Character recovery uses equivalences fixing the marked torus pointwise. -/
theorem equivalence_iff (hP : P.AmbientMarking) (hr : Reductive (P.translatedH R'.M))
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle R.M))
    (hc' : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle R'.M))
    (D : P.TranslationSection R.M) (E : P.TranslationSection R'.M) :
    (∃ x ∈ Subgroup.centralizer (P.mark.range : Set _),
      (P.translatedDatum R.M hP hc D).IsEquivalence (P.translatedDatum R'.M hP hc' E) x) ↔
      χ = ψ := by
  rw [P.translatedDatum_equivalence_iff R.M R'.M hP hr hc hc' D E,
    R.represents, R'.represents, (P.absoluteCharacter_injective S hp K).eq_iff]

variable (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
  (r : Lattice A.E.torus.R.T →* Lattice A.E.torus.R.V)
  (hr : ∀ y, r (push A.E.torus.image y) = y)
  (hσ : ∀ w x, r (rightAction P.projection A.E.torus.R.T w x) =
    rightAction P.projection A.E.torus.R.V w (r x))

/-- Section of the translated extension at a toral reference with equivariant retraction. -/
def toralSection : P.TranslationSection R.M :=
  P.toralSection R.M hP ht (WeilLift.ofRetraction P.projection T₀ R.z r hr hσ)

/-- Translation with its own central cocycle. -/
def datum : EndoscopicDatum B (P.translatedCocycle R.M) :=
  P.translatedDatum R.M hP (by exact ⟨1, (center B.toMatrixLGroup).one_mem, fun _ _ => by simp⟩)
    (R.toralSection hP ht r hr hσ)

/-- Translation in the original central class. -/
def datumAtBase (h : ambientClass P.projection T₀ (P.absoluteCharacter S hp K χ) = 1) :
    EndoscopicDatum B b :=
  P.translatedDatum R.M hP (R.central_iff.mpr h) (R.toralSection hP ht r hr hσ)

end CharacterLift
end Langlands.Stabilization.TwistedElliptic.MatrixPairing
