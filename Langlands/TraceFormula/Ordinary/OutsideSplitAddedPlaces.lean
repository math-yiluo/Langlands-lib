import Langlands.TraceFormula.Ordinary.OutsideSplitTwoTerms
import Langlands.Stabilization.Local.WeightedCharacters.DecompositionProof

/-! # The additive correction for places entering the split torus term -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj Classical
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideSplitting
open Langlands.Stabilization.Local.WeightedCharacters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The two complementary pairs when there is no intermediate Levi. -/
theorem convolution_two_levis (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hne : centralSpace R ≠ a) (hl : leviSpaces R a = {centralSpace R, a})
    (p q : Submodule ℝ E → ℂ) :
    convolution R a p q = p (centralSpace R) * q a + p a * q (centralSpace R) := by
  have hz : dCoeff R a a a = 0 := by
    by_contra hd
    exact hne (eq_central_of_self hR ha (self_mem_leviSpaces hR ha) hd).symm
  have ho : dCoeff R a a (centralSpace R) = 1 := by
    rw [dCoeff, factor_comm]
    exact dCoeff_centralSpace_self
  rw [convolution_main hR ha, hl]
  simp [Finset.sum_pair hne, hne, hz, ho]

end Langlands.TraceFormula.Ordinary.OutsideSplitting

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting OutsideEstimate

universe w
variable {K : Type} [Field K] [NumberField K] {V S U : Finset (FinitePlace K)}
  (χ : HeckeCharacter K) (hu : χ.IsUnitary)

theorem subsystem_bottom : subsystem roots ⊥ = roots := by
  rw [← Upper.roots_central, subsystem_centralSpace]

theorem axis_convolution (p q : Submodule ℝ ℝ → ℂ) :
    OutsideSplitting.convolution roots axis p q = p ⊥ * q axis + p axis * q ⊥ := by
  have h := convolution_two_levis root_set axis_levi
    (by rw [Upper.roots_central]; exact bot_ne_top)
    (by rw [Upper.roots_central, Upper.axis_levis]) p q
  rwa [Upper.roots_central] at h

include hu

theorem outsideAt_self (h : ramified χ ⊆ V) (x : ℝ) : outsideAt χ V x axis = 1 := by
  rw [outsideAt_eq_normalizing χ h hu (self_mem_leviSpaces root_set axis_levi),
    values, normalizing_self, Pi.one_apply]

theorem correctionAt_self (h : ramified χ ⊆ V) (i : V ⊆ S) (x : ℝ) :
    correctionAt χ V S x axis = 1 := by
  have ht := self_mem_leviSpaces root_set axis_levi
  obtain ⟨hr, ha, hz⟩ := subsystem_geometry root_set axis_levi ht
  have he : (leviSpaces (subsystem roots axis) axis).erase axis = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro L hL
    obtain ⟨hn, hl⟩ := Finset.mem_erase.mp hL
    exact hn (le_antisymm le_top (subsystem_levi root_set axis_levi ht hl).2)
  have eq := outsideAt_split χ hu ht i x
  rw [convolution_main hr ha, hz, he, Finset.sum_empty, add_zero, outsideAt_self χ hu h,
    outsideAt_self χ hu (h.trans i), one_mul] at eq
  exact eq.symm

theorem outsideAt_add (h : ramified χ ⊆ V) (i : V ⊆ S) (x : ℝ) :
    outsideAt χ V x ⊥ = outsideAt χ S x ⊥ + correctionAt χ V S x ⊥ := by
  rw [outsideAt_split χ hu ambient i x, subsystem_bottom, axis_convolution,
    correctionAt_self χ hu h i, outsideAt_self χ hu (h.trans i), mul_one, one_mul]

theorem correctionAt_trans (h : ramified χ ⊆ V) (i : V ⊆ S) (j : S ⊆ U) (x : ℝ) :
    correctionAt χ V U x ⊥ = correctionAt χ V S x ⊥ + correctionAt χ S U x ⊥ := by
  have eq := outsideAt_add χ hu h (i.trans j) x
  rw [outsideAt_add χ hu h i, outsideAt_add χ hu (h.trans i) j, add_assoc,
    add_comm (correctionAt χ S U x ⊥)] at eq
  exact (add_left_cancel eq).symm

theorem correctionAt_estimate (i : V ⊆ S) :
    AnalyticEstimate (fun x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) => correctionAt χ V S x.val ⊥) := by
  by_cases h : ramified χ ⊆ V
  · have ht : axis ∈ leviSpaces (subsystem roots ⊥) axis := by
      rw [subsystem_bottom]
      exact self_mem_leviSpaces root_set axis_levi
    have hb : (⊥ : Submodule ℝ ℝ) ∈ leviSpaces (subsystem roots ⊥) axis := by
      rw [subsystem_bottom]
      exact ambient
    have hd : dCoeff roots axis axis ⊥ = 1 := by
      rw [← Upper.roots_central, dCoeff, Langlands.Stabilization.Local.WeightedCharacters.factor_comm]
      exact dCoeff_centralSpace_self
    have he := changeTerm_estimate χ hu i ambient ht hb
    unfold changeTerm at he
    simpa only [subsystem_bottom, hd, Complex.ofReal_one,
      outsideAt_self χ hu (h.trans i), one_mul] using he
  simp only [correctionAt, dite_eq_right h, Pi.zero_apply]
  exact AnalyticEstimate.zero

omit hu

namespace Upper
variable (F : Type) [Field F] [NumberField F]
  (A : TestCompacts F (ambientGroup F)) (hA : IsMaximalCompact A.K)
  (D : DiscreteComponent.{w} F (group F)) (t : ℝ)
  (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : A.normOne)

local notation "P₀" => (D.support t)
local notation "X₀" => (axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)
local notation "vis" => sectionVisibleAt F A hA D t dg f

variable (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) [ν.IsAddHaarMeasure]
  {V S U : Finset (FinitePlace F)}

/-- The finite Euler correction from places in `S ∖ V`, extended by zero
on classes ramified outside `V`. -/
def addedWeight (V S : Finset (FinitePlace F)) (p : P₀) (x : ↥X₀) : ℂ :=
  correctionAt (orbitCharacter D p) V S x.val ⊥

theorem addedWeight_estimate (i : V ⊆ S) (p : P₀) : AnalyticEstimate (addedWeight F D t V S p) :=
  correctionAt_estimate (orbitCharacter D p)
    (discreteCharacter_unitary p.val (occurs_main D p.property)) i

include hC hK

theorem traceAtPairing_eq_add {r s u : D.support t → ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) → ℂ}
    (hs : ∀ p, AnalyticEstimate (s p)) (hu : ∀ p, AnalyticEstimate (u p))
    (he : ∀ p ∈ vis, ∀ x, r p x = s p x + u p x) :
    traceAtPairing F A hA D t dg f ν r =
      traceAtPairing F A hA D t dg f ν s + traceAtPairing F A hA D t dg f ν u := by
  have hi := (traceAt_absolute F A hA D t hC hK dg f ν s hs).1
  have hj := (traceAt_absolute F A hA D t hC hK dg f ν u hu).1
  simp_rw [traceAtPairing_eq, weightedAtPairing_finite F A hA D t hC hK]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  change (∫ x, traceAtTerm F A hA D t dg f r p x ∂ν) =
    (∫ x, traceAtTerm F A hA D t dg f s p x ∂ν) + ∫ x, traceAtTerm F A hA D t dg f u p x ∂ν
  rw [← integral_add (hi p) (hj p)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [traceAtTerm, he p (by simpa using hp), add_mul, mul_add])

variable (hv : ∀ p ∈ sectionVisibleAt F A hA D t dg f, ramified (orbitCharacter D p) ⊆ V)
include hv

theorem traceAtPairing_change (i : V ⊆ S) :
    traceAtPairing F A hA D t dg f ν (radiusWeight D t V ⊥) =
      traceAtPairing F A hA D t dg f ν (radiusWeight D t S ⊥) +
        traceAtPairing F A hA D t dg f ν (addedWeight F D t V S) := by
  refine traceAtPairing_eq_add F A hA D t hC hK dg f ν (fun p => ?_)
    (addedWeight_estimate F D t i) (fun p hp x => ?_)
  · exact outsideAt_estimate (V := S) (orbitCharacter D p)
      (discreteCharacter_unitary p.val (occurs_main D p.property)) ambient
  exact outsideAt_add (orbitCharacter D p)
    (discreteCharacter_unitary p.val (occurs_main D p.property)) (hv p hp) i x.val

theorem addedPairing_trans (i : V ⊆ S) (j : S ⊆ U) :
    traceAtPairing F A hA D t dg f ν (addedWeight F D t V U) =
      traceAtPairing F A hA D t dg f ν (addedWeight F D t V S) +
        traceAtPairing F A hA D t dg f ν (addedWeight F D t S U) := by
  refine traceAtPairing_eq_add F A hA D t hC hK dg f ν (addedWeight_estimate F D t i)
    (addedWeight_estimate F D t j) (fun p hp x => ?_)
  exact correctionAt_trans (orbitCharacter D p)
    (discreteCharacter_unitary p.val (occurs_main D p.property)) (hv p hp) i j x.val

/-- Change only the outside scalar, keeping the chamber operators fixed. -/
theorem mixedAtPairing_change (i : V ⊆ S) (T : RadiusOperators F A hA D t)
    (hb : HasAxisRaysAt F A hA D t dg f ν T) :
    mixedAtPairing F A hA D t dg f ν V T = mixedAtPairing F A hA D t dg f ν S T +
      traceAtPairing F A hA D t dg f ν (addedWeight F D t V S) := by
  rw [mixedAtPairing_two_terms F A hA D t hC hK dg f ν V T hb hv,
    mixedAtPairing_two_terms F A hA D t hC hK dg f ν S T hb (fun p hp => (hv p hp).trans i),
    traceAtPairing_change F A hA D t hC hK dg f ν hv i, add_right_comm]

end Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
