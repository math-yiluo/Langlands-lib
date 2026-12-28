import Langlands.TraceFormula.Ordinary.OutsideProfiles
import Langlands.TraceFormula.Ordinary.OutsideSplitIntegral

/-! # Uniform finite support over all twists at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting

universe w
variable {K : Type} [Field K] [NumberField K]
  (D : DiscreteComponent.{w} K (group K)) {t : ℝ}

/-- Hecke character on a supported orbit, trivial on the positive split centre. -/
def orbitCharacter (π : D.support t) : HeckeCharacter K :=
  discreteCharacter π.val (occurs_main D π.property)

/-- The set of classes detected at any real twist of a single ambient Hecke test. -/
def visibleOrbits (t : ℝ) (f : D.A.D.ordinary.space) : Set (D.support t) :=
  {π | ∃ x : ℝ, testTransform (orbitCharacter D π) f.val x ≠ 0}

theorem visibleOrbits_subset (f : D.A.D.ordinary.space) (b : D.A.D.ordinary.Bound)
    (hb : D.A.D.ordinary.HasBound b f.val) (π : D.support t) (hv : π ∈ visibleOrbits D t f) :
    π.val ∈ profileClasses (reductive K) (mainTerm (reductive K)) (D.data.atRadius t) D.A.D b := by
  obtain ⟨x, hx⟩ := hv
  let χ := onAdeles (twist (orbitCharacter D π) x)
  have hn : (∫ g, f.val g * χ g ∂Measure.haar) ≠ 0 := hx
  refine mem_profileClasses _ _ _ _ _ (occurs_main D π.property) π.property.1.1 χ ?_ ?_ ?_
  · intro g hg y
    have he : χ g = onAdeles (orbitCharacter D π) g := by
      unfold χ
      rw [onAdeles_twist, (characterLog_eq_zero_iff K (group K) g).mpr hg]
      simp
    rw [he]
    exact discreteCharacter_action π.val (occurs_main D π.property) g y
  · intro k hk
    apply mul_right_cancel₀ hn
    rw [← scalar_translate, ← map_inv, one_mul]
    exact integral_congr_ae (ae_of_all _ fun g => congrArg (· * χ g)
      (hb.2.2.1 k⁻¹ (b.level.inv_mem hk) g))
  · let := b.finite
    have hi : Integrable (fun g => f.val g * χ g) Measure.haar := by
      by_contra h
      exact hn (integral_undef h)
    exact scalar_profile χ hi hn (fun k : D.A.D.ordinary.K => ofInfinite K (group K) k.val)
      b.coeff hb.1

theorem finite_visibleOrbits (h : (mainTerm (reductive K)).FiniteProfiles (reductive K)
    (D.data.atRadius t) D.A.D) (f : D.A.D.ordinary.space) : (visibleOrbits D t f).Finite := by
  obtain ⟨b, hb⟩ := f.property.2.2.2
  exact ((finite_profileClasses _ _ _ _ b h).preimage
    (f := fun π : D.support t => π.val) Subtype.val_injective.injOn).subset
    (visibleOrbits_subset D f b hb)

variable {L : Submodule ℝ ℝ} (f : D.A.D.ordinary.space)
  (ν : Measure ↥(axis ⊓ Lᗮ))

/-- Weight the transform by the discrete coefficient and a scalar varying on each orbit. -/
def orbitPairing (r : (D.support t) → ↥(axis ⊓ Lᗮ) → ℂ) (π : D.support t)
    (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc π.val * (r π x * testTransform (orbitCharacter D π) f.val x.val)

theorem orbitPairing_zero (r : (D.support t) → ↥(axis ⊓ Lᗮ) → ℂ) {π : D.support t}
    (hπ : π ∉ visibleOrbits D t f) : orbitPairing D f r π = 0 := by
  funext x
  have hz : testTransform (orbitCharacter D π) f.val x.val = 0 :=
    of_not_not (fun hn => hπ ⟨x.val, hn⟩)
  rw [orbitPairing, hz, mul_zero, mul_zero, Pi.zero_apply]

variable (h : (mainTerm (reductive K)).FiniteProfiles (reductive K) (D.data.atRadius t) D.A.D)

include h in
theorem sum_integral_orbitPairing (r : (D.support t) → ↥(axis ⊓ Lᗮ) → ℂ)
    (hi : ∀ π, Integrable (orbitPairing D f r π) ν) :
    Summable (fun π => ∫ x, ‖orbitPairing D f r π x‖ ∂ν) ∧
    Integrable (fun x => ∑' π, orbitPairing D f r π x) ν ∧
    (∫ x, ∑' π, orbitPairing D f r π x ∂ν) = ∑' π, ∫ x, orbitPairing D f r π x ∂ν := by
  let S := (finite_visibleOrbits D h f).toFinset
  have hz (π : D.support t) (hp : π ∉ S) : orbitPairing D f r π = 0 :=
    orbitPairing_zero D f r (by simpa [S] using hp)
  have he (x : ↥(axis ⊓ Lᗮ)) : (∑' π, orbitPairing D f r π x) =
      ∑ π ∈ S, orbitPairing D f r π x :=
    tsum_eq_sum fun π hp => congrFun (hz π hp) x
  refine ⟨summable_of_ne_finset_zero (s := S) (fun π hp => ?_), ?_, ?_⟩
  · simp [hz π hp]
  · simp_rw [he]
    exact integrable_finsetSum S fun π _ => hi π
  · simp_rw [he]
    rw [integral_finsetSum S (fun π _ => hi π)]
    exact (tsum_eq_sum (s := S) fun π hp => by simp [hz π hp]).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
