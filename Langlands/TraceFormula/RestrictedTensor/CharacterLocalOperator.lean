import Langlands.TraceFormula.RestrictedTensor.LocalTrace

/-! # Local Hecke operators and character intertwiners -/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula.RestrictedTensor

section Smooth

variable {Gv V : Type*} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

/-- Commutation on an open subgroup suffices to preserve smooth finite rank. -/
theorem preservesSmoothFiniteRank_of_commutes_on_openSubgroup
    (L : OpenSubgroup Gv) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g ∈ L, ∀ x, ρ g (Aρ x) = Aρ (ρ g x)) :
    PreservesSmoothFiniteRank ρ Aρ := by
  have hAs (g : Gv) (hg : g ∈ L) (x : V) :
      Aρ.symm (ρ g x) = ρ g (Aρ.symm x) := by
    apply Aρ.injective
    rw [Aρ.apply_symm_apply, ← hA g hg, Aρ.apply_symm_apply]
  have hpre {y : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y) :
      IsSmoothFiniteRank ρ (y ∘ₗ Aρ.symm.toLinearMap) := by
    obtain ⟨K, hK, hinv, hrange⟩ := hy
    refine ⟨K ⊓ L, hK.inter_right L.isClosed, fun g hg => ?_, fun x => ?_⟩
    · apply LinearMap.ext
      intro x
      change y (Aρ.symm (ρ g x)) = y (Aρ.symm x)
      rw [hAs g hg.2]
      exact DFunLike.congr_fun (hinv g hg.1) (Aρ.symm x)
    · exact (mem_fixedVectors_iff (ρ := ρ)).mpr fun g hg =>
        (mem_fixedVectors_iff (ρ := ρ)).mp (hrange (Aρ.symm x)) g hg.1
  constructor
  · intro y hy
    obtain ⟨K, hK, hinv, hrange⟩ := hpre hy
    refine ⟨K ⊓ L, hK.inter_right L.isClosed, fun g hg => ?_, fun x => ?_⟩
    · change (Aρ.toLinearMap ∘ₗ (y ∘ₗ Aρ.symm.toLinearMap)) ∘ₗ ρ g = _
      rw [LinearMap.comp_assoc, hinv g hg.1]
    · refine (mem_fixedVectors_iff (ρ := ρ)).mpr fun g hg => ?_
      change ρ g (Aρ (y (Aρ.symm x))) = Aρ (y (Aρ.symm x))
      rw [hA g hg.2]
      exact congrArg Aρ ((mem_fixedVectors_iff (ρ := ρ)).mp (hrange x) g hg.1)
  · intro y hy
    exact hpre hy

/-- An intertwiner for a character with open kernel preserves smooth finite rank. -/
def CharacterIntertwinerSmoothFiniteRankStatement
    (ρ : Representation ℂ Gv V) (χ : Gv →* ℂˣ) : Prop :=
  have := ‹IsTopologicalGroup Gv›;
  IsOpen (χ.ker : Set Gv) →
    ∀ Aρ : V ≃ₗ[ℂ] V, (∀ g x, ρ g (Aρ x) = (χ g : ℂ) • Aρ (ρ g x)) →
      PreservesSmoothFiniteRank ρ Aρ

theorem characterIntertwinerSmoothFiniteRank (χ : Gv →* ℂˣ) :
    CharacterIntertwinerSmoothFiniteRankStatement ρ χ := by
  intro hχ Aρ hA
  let L : OpenSubgroup Gv := ⟨χ.ker, hχ⟩
  refine preservesSmoothFiniteRank_of_commutes_on_openSubgroup L Aρ fun g hg x => ?_
  have hg' : χ g = 1 := hg
  rw [hA, hg', Units.val_one, one_smul]

end Smooth

section Operators

variable {A Gv V E : Type*} [Group A] [Group Gv] [TopologicalSpace Gv]
  [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv]
  (μ : Measure Gv) [μ.IsHaarMeasure] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}
  (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun g => π (ι g) x)
  (hρ : IsSmooth ρ) (hsep : OccurrencesSeparate π ι ρ)

include hsep in
/-- An operator with scalar covariance conjugates the local Hecke operators by the
corresponding local intertwiner. -/
theorem localOperator_characterTwist (χ : Gv →* ℂˣ) (I : E →L[ℂ] E)
    (hI : ∀ g x, π (ι g) (I x) = (χ g : ℂ) • I (π (ι g) x)) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, ρ g (Aρ x) = (χ g : ℂ) • Aρ (ρ g x)) {z : Module.End ℂ V}
    (hz : IsHeckeOperator μ ρ hρ z)
    (hz' : IsHeckeOperator μ ρ hρ (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap)) :
    I ∘L localOperator μ π ι hπnorm hcont hρ z =
      localOperator μ π ι hπnorm hcont hρ (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap) ∘L I :=
  hsep _ _ fun j hj v => by
    have hAs (g : Gv) (x : V) :
        Aρ.symm (ρ g x) = (χ g : ℂ) • ρ g (Aρ.symm x) := by
      apply Aρ.injective
      rw [Aρ.apply_symm_apply, map_smul, ← hA, Aρ.apply_symm_apply]
    let j' := (I : E →ₗ[ℂ] E) ∘ₗ j ∘ₗ Aρ.symm.toLinearMap
    have hj' : IsOccurrence π ι ρ j' := by
      intro g x
      change I (j (Aρ.symm (ρ g x))) = π (ι g) (I (j (Aρ.symm x)))
      rw [hAs, map_smul, map_smul, hj, hI]
    have h := localOperator_occurrence μ π ι hπnorm hcont hρ hz' hj' (Aρ v)
    change localOperator μ π ι hπnorm hcont hρ _
      (I (j (Aρ.symm (Aρ v)))) = I (j (Aρ.symm (Aρ (z (Aρ.symm (Aρ v)))))) at h
    simp only [LinearEquiv.symm_apply_apply] at h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      localOperator_occurrence μ π ι hπnorm hcont hρ hz hj, h]

end Operators

end Langlands.TraceFormula.RestrictedTensor
