import Langlands.TraceFormula.TwistedDiscrete.ProfileMultiplicity
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof
import Langlands.Representation.RealReductive.UnitaryFiniteLengthDecompositionProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Compact profiles for unitary representations of finite length -/

noncomputable section

open Module Matrix Langlands.Archimedean Langlands.RealReductive Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1000000

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)

private theorem irreducible_intertwiner_bound (hu : π.IsUnitary) (hirr : π.IsIrreducible)
    (m : ℕ) (τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ) (hτ : Continuous τ) :
    FiniteDimensional ℂ (intertwiners π.action R.maximalCompact m τ) ∧
      (finrank ℂ (intertwiners π.action R.maximalCompact m τ) : ℝ) ≤ m := by
  suffices h : HasKTypeMultiplicityBound R π 1 by
    simpa only [one_mul] using intertwiners_bound_of_irreducible π.action R.maximalCompact 1 h m τ hτ
  intro d σ hσ hi
  have h := finrank_intertwiners_le_of_isStarPolar R.complexMatrixRealization
    R.isEmbedding_complexMatrixRealization R.isStarPolar_complexMatrixRealization R.maximalCompact
    R.unitaryPreimage_complexMatrixRealization.symm π.action π.continuous_action hu hirr d σ hσ hi
  refine ⟨h.1,?_⟩
  rw [one_mul]
  exact_mod_cast h.2

/-- A finite spanning family of closed irreducible invariant subspaces bounds all
compact-type multiplicities by the number of summands times the dimension of the type. -/
theorem finite_sum_intertwiner_bound (hu : π.IsUnitary) {n : ℕ} (W : Fin n → Submodule ℂ π.Space)
    (hW : ∀ i, IsIrreducibleSubrepresentation (linearRepresentation π.action) (W i))
    (htop : (⨆ i, W i) = ⊤) (m : ℕ) (τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ)
    (hτ : Continuous τ) :
    FiniteDimensional ℂ (intertwiners π.action R.maximalCompact m τ) ∧
      (finrank ℂ (intertwiners π.action R.maximalCompact m τ) : ℝ) ≤ (n : ℝ) * m := by
  let V (i : Fin n) := π.restrictSub (W i) (hW i).1 (hW i).2.2.1
  let T := intertwiners π.action R.maximalCompact m τ
  let S (i : Fin n) := intertwiners (V i).action R.maximalCompact m τ
  have hb (i : Fin n) : FiniteDimensional ℂ (S i) ∧ (finrank ℂ (S i) : ℝ) ≤ m := by
    have hi : (V i).IsIrreducible := by
      refine ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW i).2.1,?_⟩
      exact eq_bot_or_eq_top_of_isIrreducibleSubrepresentation (linearRepresentation π.action)
        (hW i) (V i).action (fun _ _ => rfl)
    exact irreducible_intertwiner_bound R (V i) (fun g x y => hu g x y) hi m τ hτ
  have hnorm (g : G) (x : π.Space) : ‖linearRepresentation π.action g x‖ = ‖x‖ := by
    change ‖π.action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  let : ∀ i, CompleteSpace (W i) := fun i => (hW i).1.completeSpace_coe
  let P (i : Fin n) := (W i).orthogonalProjectionOnto
  let f : T →ₗ[ℂ] ∀ i, S i := LinearMap.pi fun i =>
    LinearMap.codRestrict (S i) ((LinearMap.llcomp ℂ _ _ _ (P i).toLinearMap).comp T.subtype)
      fun a k y => by
        change P i (a.val (τ k *ᵥ y)) = (V i).action k.val (P i (a.val y))
        rw [a.property k y]
        exact Subtype.ext (starProjection_map_of_invariant (linearRepresentation π.action) hnorm
          (W i) (hW i).2.2.1 k.val (a.val y))
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro a ha
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    have h : a.val y ∈ ⨅ i, (W i)ᗮ := by
      apply (Submodule.mem_iInf _).mpr
      intro i
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
        (congrArg (fun b : ∀ j, S j => (b i).val y) ha)
    rw [Submodule.iInf_orthogonal, htop, Submodule.top_orthogonal_eq_bot] at h
    exact h
  let : ∀ i, FiniteDimensional ℂ (S i) := fun i => (hb i).1
  refine ⟨FiniteDimensional.of_injective f hf, le_trans
    (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)) ?_⟩
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)

/-- An admissible unitary representation of inner type with a fixed infinitesimal
character has a linear bound on the dimensions cut out by arbitrary compact profiles. -/
theorem finiteLength_profile_bound (hi : R.IsInnerType) (hu : π.IsUnitary)
    (ha : IsAdmissibleLC π.action R.maximalCompact)
    (hchar : ∀ ρ dπ, IsHarishChandraModuleOf R π.toFrechet ρ dπ →
      ∃ χ, HasSpecifiedInfinitesimalCharacter R dπ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Submodule ℂ (R.maximalCompact → ℂ)), FiniteDimensional ℂ E →
      ∀ X : Submodule ℂ π.Space,
        (∀ x ∈ X, ∀ ℓ : π.Space →L[ℂ] ℂ, (fun k : R.maximalCompact => ℓ (π.action k.val x)) ∈ E) →
        FiniteDimensional ℂ X ∧ (finrank ℂ X : ℝ) ≤ C * finrank ℂ E := by
  obtain ⟨ρ,dπ,hHC⟩ := harishChandraModuleExists 𝔸 G R π.toFrechet
  obtain ⟨χ,hχ⟩ := hchar ρ dπ hHC
  have hadm := isAdmissibleGKModule_of_harishChandraSpace R π.toFrechet ρ hHC.1 ha
  have hlen := (infinitesimalCharacterFiniteLength.{u,v,w} 𝔸 G R hi χ).2 _ ρ dπ hHC.2.2 hadm hχ
  obtain ⟨n,W,hW,_,htop⟩ := unitaryFiniteLengthDecomposition 𝔸 G R π ρ dπ hu ha hHC hlen.1
  refine ⟨n,Nat.cast_nonneg _,fun E hE => ?_⟩
  exact finrank_le_of_profiles π.action π.continuous_action R.maximalCompact n (Nat.cast_nonneg _)
    (finite_sum_intertwiner_bound R π hu W hW htop) E

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
