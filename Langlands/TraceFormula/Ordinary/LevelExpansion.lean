import Langlands.TraceFormula.Ordinary.InvariantCharacter

/-! # Spectral descent on central level tests and separation of the ordinary term -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

open LeviSystem

universe u v

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} (D : L.CharacterData.{u,v})

/-- The unweighted local recursion is complex-linear on the original test space. -/
theorem invariantCharacterOn_linear (N M : S.Levi) (π : L.Rep M) (c : ℂ) (f g : L.Tests N) :
    invariantCharacterOn D N M π (c • f + g) =
      c * invariantCharacterOn D N M π f + invariantCharacterOn D N M π g := by
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    by_cases h : M ≤ N
    · simp only [invariantCharacterOn_eq D N M h, map_add, map_smul,
        smul_eq_mul]
      have he (K : S.Levi) (hk : K < N) :
          invariantCharacterOn D K M π (D.lift N K hk (c • f + g)) =
            c * invariantCharacterOn D K M π (D.lift N K hk f) +
              invariantCharacterOn D K M π (D.lift N K hk g) := by
        unfold LeviInputs.Level.CharacterData.lift
        rw [map_add, map_smul, ih K hk]
      rw [mul_sub, sub_add_sub_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun K _ => by by_cases hk : K < N <;> simp [hk, he]
    · simp [invariantCharacterOn_zero D N M h]

def invariantCharacterLinear (N M : S.Levi) (π : L.Rep M) : L.Tests N →ₗ[ℂ] ℂ where
  toFun := invariantCharacterOn D N M π
  map_add' f g := by simpa using invariantCharacterOn_linear D N M π 1 f g
  map_smul' c f := by
    have hz : invariantCharacterOn D N M π 0 = 0 := by
      have he := invariantCharacterOn_linear D N M π 1 0 0
      simp only [one_smul, add_zero, one_mul] at he
      exact (add_left_cancel (show invariantCharacterOn D N M π 0 + invariantCharacterOn D N M π 0 =
        invariantCharacterOn D N M π 0 + 0 by rw [← he, add_zero]))
    simpa [hz] using invariantCharacterOn_linear D N M π c f 0

variable [∀ M, MeasurableSpace (L.Rep.{u} M)] (dπ : ∀ M, Measure (L.Rep.{u} M))
  (a : ∀ M, L.Rep.{u} M → ℂ)

/-- Equation (3.16), for the measure and full coefficient at the chosen radius. -/
def unitaryContribution (f : L.Tests S.ambient) : ℂ :=
  ∫ π, a S.ambient π * D.ordinary S.ambient π f ∂dπ S.ambient

variable (hi : ∀ N M (h : M ≤ N) (f : L.Tests N),
  Integrable (fun π => a M π * D.weighted N M h π f) (dπ M))

include hi in
theorem integrable_invariantCharacterOn (N M : S.Levi) (f : L.Tests N) :
    Integrable (fun π => a M π * invariantCharacterOn D N M π f) (dπ M) :=
  integrable_localTerm D.lift D.values dπ a hi N M f

include hi in
theorem integrable_norm_invariantCharacter (M : S.Levi) (f : L.Tests S.ambient) :
    Integrable (fun π => ‖a M π‖ * ‖invariantCharacter D M π f‖) (dπ M) := by
  simpa only [invariantCharacter, norm_mul] using
    (integrable_invariantCharacterOn D dπ a hi S.ambient M f).norm

variable (P : B.Spectra) (t : ℝ)
  (hJ : ∀ N (f : L.Tests N), (B.group N).JAt (P N) (L.atLevi N) t f =
    spectralSum dπ a (weightedTerm D.values) N f)

include hi hJ in
/-- Passage from (3.15) on all Levis to (3.13) on the ambient group. -/
theorem invariantAt_expansion (f : L.Tests S.ambient) :
    invariantAt D.transforms P t f = ∑ M : S.Levi, S.weight S.ambient M *
      ∫ π, a M π * invariantCharacter D M π f ∂dπ M :=
  spectralDescent D.lift D.values dπ a hi (L.radius P t) hJ S.ambient f

include hi hJ in
theorem invariantAt_split (f : L.Tests S.ambient) :
    invariantAt D.transforms P t f = unitaryContribution D dπ a f +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, a M π * invariantCharacter D M π f ∂dπ M := by
  rw [invariantAt_expansion D dπ a hi P t hJ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ S.ambient)]
  simp only [invariantCharacter, invariantCharacterOn_self, weight_self, one_mul,
    unitaryContribution]

include hi hJ in
/-- Only the ordinary term survives when each proper measure is concentrated
on the selected trace coordinates. -/
theorem invariantAt_of_ae_coordinate
    (hc : ∀ M : S.Levi, M < S.ambient → ∀ᵐ π ∂dπ M, π ∈ D.coordinates M)
    (f : L.Tests S.ambient) : invariantAt D.transforms P t f = unitaryContribution D dπ a f := by
  rw [invariantAt_split D dπ a hi P t hJ, Finset.sum_eq_zero, add_zero]
  intro M hM
  have h : M < S.ambient := lt_of_le_of_ne (S.le_ambient M) (Finset.mem_erase.mp hM).1
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [hc M h] with π hπ
  exact mul_eq_zero_of_right _ (invariantCharacterOn_of_coordinate D S.ambient M h π hπ f)

end Langlands.TraceFormula.Ordinary
