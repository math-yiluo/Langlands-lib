import Langlands.TraceFormula.Ordinary.NormalizedRadius

/-! # The ordinary specialization of the normalized radius formula on a K-group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

universe w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom componentFintype DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    (D : DiscreteSystem.{w} G)

namespace DiscreteSystem

/-- Profiles for the height coordinates of the components. -/
abbrev Profiles := ∀ i, HeightProfile (EuclideanSpace ℝ (Fin (D.component i).data.rank))

/-- A compactly supported choice on every component. -/
def compactProfiles : D.Profiles := fun _ => HeightProfile.bump _

/-- Lifts on the component norm-one groups. -/
abbrev Lifts := ∀ i, (D.component i).A.D.normOne

theorem compactProfiles_extend (g : D.Lifts) (i : G.Index) :
    HasCompactSupport ((D.compactProfiles i).extend (D.component i).data.induction.hG
      (D.component i).data.coordinates (g i).val) :=
  (D.compactProfiles i).compact_extend _ _ _ HeightProfile.compact_bump

namespace Level

variable {D} (L : D.Level) (t : ℝ) (b : D.Profiles)

/-- Project each normalized radius sum and convert its fibre Haar to the
chosen component Haar before taking the finite sum. -/
def normalizedLift (g : D.Lifts) : ℂ :=
  ∑ i : G.Index, (D.component i).normalizedAverage (L.levels i) L.finite
    (D.component i).data.coordinates (b i) t (g i) /
    (((D.component i).fibreFactor (D.component i).data.coordinates : ℝ) : ℂ)

/-- Normalized comparison on the chosen lifts. -/
def normalizedAt (f : L.Tests) : ℂ := L.normalizedLift t b fun i => (L.test i).lift (f i)

private theorem cancel_factor (i : G.Index) (a : ℂ) :
    (((D.component i).fibreFactor (D.component i).data.coordinates : ℝ) : ℂ) * a /
      (((D.component i).fibreFactor (D.component i).data.coordinates : ℝ) : ℂ) = a := by
  have h := (D.component i).fibreFactor_pos (D.component i).data.coordinates
  have hn : (((D.component i).fibreFactor (D.component i).data.coordinates : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h.ne'
  exact mul_div_cancel_left₀ a hn

theorem normalizedLift_eq (f : L.Tests) (he : L.Estimated t f)
    (g : D.Lifts) (hg : ∀ i, (D.component i).Estimated t (g i))
    (hl : ∀ i, (D.component i).A.project (g i) = ((L.test i).adelic (f i)).val) :
    L.normalizedLift t b g = discreteAt D L t f := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(D.component i).normalizedAverage_lift _ _ _ _ t (g i) (L.test i) (L.outside i)
    (L.sphericalOff i) (f i) (he i) (hg i) (hl i)]
  exact cancel_factor (D := D) i _

theorem normalizedAt_eq (f : L.Tests) (he : L.Estimated t f) :
    L.normalizedAt t b f = discreteAt D L t f :=
  L.normalizedLift_eq t b f he _ he fun i => (L.test i).project_lift (f i)

theorem normalizedAt_expansion (f : L.Tests) (he : L.Estimated t f) :
    HasSum (fun π : D.Support t => aDisc D (D.tag π) * L.value (D.tag π) f)
      (L.normalizedAt t b f) := by
  rw [L.normalizedAt_eq t b f he]
  exact discreteAt_expansion D L t f he

end Level
end DiscreteSystem
end Langlands.TraceFormula.Ordinary
