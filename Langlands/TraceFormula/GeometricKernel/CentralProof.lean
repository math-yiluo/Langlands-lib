import Langlands.TraceFormula.GeometricKernel.Central
import Langlands.Endoscopy.Truncation.KernelFinitenessProof
import Langlands.Global.AdelicPositiveImageClosed

/-! # Uniform support and continuity of the positive central average -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation RestrictionSplitCentre

namespace CentralAverageProof

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G

private theorem closed_centre : IsClosed (Z : Set A) := by
  rw [canonicalSubgroup_eq_imageSubgroup]
  have hs := (isSplitComponent_canonicalComponent F G).1.1
  let : IsClosedImmersion (canonicalComponent F G).hom.hom.left := hs.2
  let : IsAffine (canonicalTorus F G).X.left :=
    isAffine_of_isAffineHom (canonicalComponent F G).hom.hom.left
  exact PositiveRealTorus.isClosed_imageSubgroup F G _ _

/-- The possible multipliers lie in the preimage of `C * D⁻¹` in the closed subgroup. -/
theorem compact_multipliers {C : Set A} (hC : IsCompact C) (D : Set A) (hD : IsCompact D) :
    ∃ B : Set Z, IsCompact B ∧ ∀ g ∈ D, ∀ z : Z, z.val * g ∈ C → z ∈ B := by
  refine ⟨Subtype.val ⁻¹' (C * D⁻¹),
    (closed_centre (F := F) (G := G)).isClosedEmbedding_subtypeVal.isCompact_preimage
      (hC.mul hD.inv), ?_⟩
  intro g hg z hz
  exact ⟨z.val * g, hz, g⁻¹, Set.inv_mem_inv.mpr hg, mul_inv_cancel_right _ _⟩

private theorem in_saturation {C : Set A} {g : A} {z : Z} (hz : z.val * g ∈ C) :
    ∃ a : Z, ∃ c ∈ C, g = a.val * c :=
  ⟨z⁻¹, z.val * g, hz, (inv_mul_cancel_left _ _).symm⟩

/-- One finite set works for all central translates and all tests supported in `C`. -/
theorem finite_indices (hG : IsConnectedReductive G) {C : Set A} (hC : IsCompact C)
    (θ : A ≃ₜ* A) (D E : Set A) (hD : IsCompact D) (hE : IsCompact E) :
    ∃ S : Finset Γ, ∀ x ∈ D, ∀ y ∈ E, ∀ (δ : Γ) (z : Z),
      z.val * (x⁻¹ * δ.val * θ y) ∈ C → δ ∈ S := by
  let U := {g : A | ∃ a : Z, ∃ c ∈ C, g = a.val * c}
  have hs := KernelFinitenessProof.finite_support hG (f := U.indicator (fun _ => (1 : ℂ)))
    hC (fun g hg => show g ∈ U from Set.mem_of_indicator_ne_zero hg) θ.continuous hD hE
  refine ⟨hs.toFinset, ?_⟩
  intro x hx y hy δ z hz
  refine hs.mem_toFinset.mpr ⟨x, hx, y, hy, ?_⟩
  rw [Set.indicator_of_mem]
  · exact one_ne_zero
  · exact in_saturation (z := z) hz

private theorem average_invariant (hG : IsConnectedReductive G) (f : A → ℂ) (a : Z) (g : A) :
    centralAverage Z (positiveCentreHaarMeasure F G hG) f (a.val * g) =
      centralAverage Z (positiveCentreHaarMeasure F G hG) f g := by
  have hcomm (z : Z) : a * z = z * a := by
    apply (positiveCentreLogEquiv F G hG).injective
    rw [map_mul, map_mul, mul_comm]
  simpa only [centralAverage, hcomm, Subgroup.coe_mul, mul_assoc] using
    integral_mul_left_eq_self («μ» := positiveCentreHaarMeasure F G hG)
      (fun z : Z => f (z.val * g)) a

private theorem continuous_average (hG : IsConnectedReductive G) {C : Set A} (hC : IsCompact C)
    {f : A → ℂ} (hf : Continuous f) (hs : Function.support f ⊆ C) :
    Continuous (centralAverage Z (positiveCentreHaarMeasure F G hG) f) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨D, hD, hDg⟩ := exists_compact_mem_nhds g
  obtain ⟨B, hB, hbound⟩ := compact_multipliers hC D hD
  have hc : Continuous (fun p : A × Z => f (p.2.val * p.1)) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  have hz (x : A) (z : Z) (hx : x ∈ D) (hb : z ∉ B) : f (z.val * x) = 0 := by
    by_contra hn
    exact hb (hbound x hx z (hs hn))
  exact (continuousOn_integral_of_compact_support («μ» := positiveCentreHaarMeasure F G hG)
    (f := fun x (z : Z) => f (z.val * x)) hB hc.continuousOn hz).continuousAt hDg

end CentralAverageProof

open CentralAverageProof

/-- Central averaging produces a continuous invariant kernel test with uniform support bounds. -/
theorem centralAverageStatement : CentralAverageStatement := by
  intro F _ _ G _ _ hG A Z dz Γ C hC
  refine ⟨compact_multipliers hC, finite_indices hG hC, ?_⟩
  intro f hf hs f₁
  have hs₁ (g : A) (hg : f₁ g ≠ 0) : ∃ a : Z, ∃ c ∈ C, g = a.val * c := by
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hg
    exact in_saturation (z := z) (hs hz)
  refine ⟨?_, ⟨continuous_average hG hC hf hs, ?_, C, hC, hs₁⟩, hs₁, ?_⟩
  · intro g
    obtain ⟨B, hB, hbound⟩ := compact_multipliers hC {g} isCompact_singleton
    exact (hf.comp (continuous_subtype_val.mul_const g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hB (fun z hz => hbound g rfl z (hs hz)))
  · intro a g
    simpa using average_invariant hG f a g
  · intro θ D E hD hE
    exact KernelFinitenessProof.finite_support hG hC hs₁ θ.continuous hD hE

end Langlands.TraceFormula.GeometricKernel
