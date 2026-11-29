import Langlands.TraceFormula.AdelicFiniteSchwartzTensor
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.FinitePlacePositiveTensor

/-! # Compact bounds for adelic tests and their positive averages -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  (s : Finset (FinitePlace K))
  (U : (v : FinitePlace K) → Subgroup (PlaceGroupPoints K G (.inr v)))

local notation "A" => AdelicGroupPoints K G
local notation "A∞" => InfiniteAdelicGroupPoints K G
local notation "Af" => FiniteAdelicGroupPoints K G
local notation "H" => normOneSubgroup K G

private theorem isCompact_finiteCoordinateBox
    (hTail : IsClopen (finiteTensorTail K G s U : Set Af))
    (hInt : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ U v})
    (sets : (v : FinitePlace K) → Set (PlaceGroupPoints K G (.inr v)))
    (hSets : ∀ v ∈ s, IsCompact (sets v) ∧ IsClopen (sets v)) :
    IsCompact {x : Af | x ∈ finiteTensorTail K G s U ∧
      ∀ v ∈ s, finiteTensorProjection K G v x ∈ sets v} := by
  classical
  let b (v : FinitePlace K) : SchwartzBruhat (PlaceGroupPoints K G (.inr v)) :=
    if hv : v ∈ s then characteristic (hSets v hv).2 (hSets v hv).1 else 0
  let g := finiteSchwartzTensor K G s U hTail hInt b
  have hb (v : FinitePlace K) (hv : v ∈ s) (x : PlaceGroupPoints K G (.inr v)) :
      b v x ≠ 0 ↔ x ∈ sets v := by
    have h := Set.ext_iff.mp (support_characteristic (hSets v hv).2 (hSets v hv).1) x
    simpa only [b, dite_eq_left hv, Function.mem_support] using h
  have hSupport : Function.support (g : Af → ℂ) =
      {x : Af | x ∈ finiteTensorTail K G s U ∧
        ∀ v ∈ s, finiteTensorProjection K G v x ∈ sets v} := by
    ext x
    change g x ≠ 0 ↔ _
    dsimp only [g]
    rw [finiteSchwartzTensor_apply]
    by_cases hx : x ∈ (finiteTensorTail K G s U : Set Af)
    · rw [Set.indicator_of_mem hx]
      change (∏ v ∈ s, b v (finiteTensorProjection K G v x)) ≠ 0 ↔
        x ∈ finiteTensorTail K G s U ∧ ∀ v ∈ s, finiteTensorProjection K G v x ∈ sets v
      refine ⟨fun h => ⟨hx, fun v hv => (hb v hv _).mp ?_⟩, fun h => ?_⟩
      · exact fun hz => h (Finset.prod_eq_zero hv hz)
      · exact Finset.prod_ne_zero_iff.mpr fun v hv => (hb v hv _).mpr (h.2 v hv)
    · rw [Set.indicator_of_notMem hx]
      exact ⟨fun hn => (hn rfl).elim, fun h => (hx h.1).elim⟩
  exact hSupport ▸ isCompact_support g

/-- An archimedean compact set and compact clopen bounds at retained finite
places yield one compact norm-one bound for all positive averages of tests
supported in the box with the prescribed integral tail. The norm-one bound
satisfies the same retained finite-place restrictions. -/
def AdelicSmoothingCompactBoundsStatement : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
    (_hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (_e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (_hTail : IsClopen (finiteTensorTail K G s U : Set Af))
    (_hInt : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ U v})
    (CInf : Set A∞) (_hCInf : IsCompact CInf)
    (sets : (v : FinitePlace K) → Set (PlaceGroupPoints K G (.inr v))),
    (∀ v ∈ s, IsCompact (sets v) ∧ IsClopen (sets v)) →
    let Ω : Set A := {x | infinite K G x ∈ CInf ∧ (∀ v ∉ s, atPlace K G (.inr v) x ∈ U v) ∧
      ∀ v ∈ s, atPlace K G (.inr v) x ∈ sets v}
    ∃ C : Set H, IsCompact C ∧
      (∀ x ∈ C, ∀ v ∈ s, atPlace K G (.inr v) x ∈ sets v) ∧
      ∀ (ρ : Measure (intrinsicSubgroup K T)) (f : A → ℂ), Function.support f ⊆ Ω →
        Function.support (normOnePositiveAverage K G T i ρ f) ⊆ C

theorem adelicSmoothingCompactBounds : AdelicSmoothingCompactBoundsStatement K G s U := by
  intro T i hi _ I _ e hTail hInt CInf hCInf sets hSets Ω
  let Cfin : Set Af := {x | x ∈ finiteTensorTail K G s U ∧
    ∀ v ∈ s, finiteTensorProjection K G v x ∈ sets v}
  have hCfin : IsCompact Cfin := isCompact_finiteCoordinateBox K G s U hTail hInt sets hSets
  have hΩ : IsCompact Ω := by
    have he : Ω = (AdelicGroupPoints.split K G) ⁻¹' (CInf ×ˢ Cfin) := by
      ext x
      change (_ ∈ CInf ∧ (_ : Prop) ∧ _) ↔ _ ∈ CInf ×ˢ Cfin
      change (_ ∈ CInf ∧ (_ : Prop) ∧ _) ↔
        infinite K G x ∈ CInf ∧ finite K G x ∈ Cfin
      simp only [Cfin, Set.mem_ofPred_eq, mem_finiteTensorTail, finiteTensorProjection_finite]
    rw [he]
    exact (AdelicGroupPoints.split K G).toHomeomorph.isCompact_preimage.mpr (hCInf.prod hCfin)
  obtain ⟨C, hC, hProj, hAverage⟩ := positiveAverageOrbitSupport K G T i hi I e Ω hΩ
  refine ⟨C, hC, ?_, ?_⟩
  · intro x hx v hv
    obtain ⟨y, hy, hxy⟩ := hProj x hx
    exact hxy v ▸ hy.2.2 v hv
  · intro ρ f hf x hx
    exact ((hAverage ρ f hf).1 x hx).1

end Langlands.TraceFormula
