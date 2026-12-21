import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate

/-! # Recovering vectors with prescribed compact profiles from closed summands -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the intersections of a subspace with the summands are contained in one
finite-dimensional space, they span its intersection with the closed sum provided the
orthogonal projections preserve the subspace. -/
theorem inf_closure_sSup_of_finite [CompleteSpace H] (S : Set (Submodule ℂ H))
    (hS : ∀ V ∈ S, IsClosed (V : Set H)) (X W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ∀ V ∈ S, V ⊓ X ≤ W)
    (hX : ∀ V ∈ S, ∀ [V.HasOrthogonalProjection], ∀ x ∈ X, V.starProjection x ∈ X) :
    (sSup S).topologicalClosure ⊓ X = ⨆ V : S, V.val ⊓ X := by
  let Y := ⨆ V : S, V.val ⊓ X
  have hYX : Y ≤ X := iSup_le fun _ => inf_le_right
  have hYD : Y ≤ (sSup S).topologicalClosure := iSup_le fun V =>
    (inf_le_left.trans (le_sSup V.property)).trans (Submodule.le_topologicalClosure _)
  have hYW : Y ≤ W := iSup_le fun V => hW V.val V.property
  have : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le hYW
  refine le_antisymm ?_ (le_inf hYD hYX)
  intro x hx
  let z := x - Y.starProjection x
  have hzX : z ∈ X := X.sub_mem hx.2 (hYX (Y.starProjection_apply_mem _))
  have hzD : z ∈ (sSup S).topologicalClosure :=
    (sSup S).topologicalClosure.sub_mem hx.1 (hYD (Y.starProjection_apply_mem _))
  have hzY : z ∈ Yᗮ := Y.sub_starProjection_mem_orthogonal x
  have horth : (sSup S).topologicalClosure ≤ (ℂ ∙ z)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply sSup_le
    intro V hV
    have : CompleteSpace V := (hS V hV).completeSpace_coe
    have hproj : V.starProjection z ∈ Y :=
      (le_iSup (fun U : S => U.val ⊓ X) (⟨V,hV⟩ : S) : V ⊓ X ≤ Y)
        ⟨V.starProjection_apply_mem _, hX V hV z hzX⟩
    have hn := V.starProjection_inner_eq_zero z _ (V.starProjection_apply_mem z)
    rw [inner_sub_left, (Y.mem_orthogonal' _).mp hzY _ hproj, zero_sub, neg_eq_zero,
      inner_self_eq_zero] at hn
    intro y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa [hn] using V.starProjection_inner_eq_zero z y hy
  have hz : z = 0 := inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (horth hzD))
  exact (sub_eq_zero.mp hz).symm ▸ Y.starProjection_apply_mem x

/-- Scalar coefficient interpolation is also an identity of orbit vectors. -/
theorem exists_orbit_interpolation {K : Type*} (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E]
    (a : K → H) (ha : ∀ ℓ : H →L[ℂ] ℂ, (fun k => ℓ (a k)) ∈ E) :
    ∃ (m : ℕ) (t : Fin m → K) (u : Fin m → K → ℂ), (∀ i, u i ∈ E) ∧
      ∀ k, a k = ∑ i, u i k • a (t i) := by
  obtain ⟨m,t,u,hu,h⟩ := exists_interpolation E
  refine ⟨m,t,u,hu,fun k => ?_⟩
  apply ext_inner_left ℂ
  intro y
  rw [inner_sum]
  refine (h _ (ha (innerSL ℂ y)) k).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [inner_smul_right]
  exact mul_comm _ _

theorem finiteDimensional_of_orbit_interpolation {K : Type*} (a : K → H)
    {m : ℕ} (t : Fin m → K) (u : Fin m → K → ℂ) (h : ∀ k, a k = ∑ i, u i k • a (t i)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range a)) := by
  let W := Submodule.span ℂ (Set.range fun i => a (t i))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  rw [h k]
  exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G

/-- The intersection of the fixed-level subspace and the prescribed compact profiles. -/
def profileAtLevel (ρ : Representation ℂ A H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (K : Subgroup M) (J : OpenSubgroup Af) (E : Submodule ℂ (K → ℂ)) : Submodule ℂ H :=
  (⨅ b : J, LinearMap.ker (ρ (ofFinite F G b.val) - LinearMap.id)) ⊓
    hilbertCompactProfileSubspace (boundedAction ρ hρ) K E

theorem mem_profileAtLevel (ρ : Representation ℂ A H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (K : Subgroup M) (J : OpenSubgroup Af) (E : Submodule ℂ (K → ℂ)) (x : H) :
    x ∈ profileAtLevel ρ hρ K J E ↔ (∀ b ∈ J, ρ (ofFinite F G b) x = x) ∧
      ∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (ρ (ofInfinite F G k.val) x)) ∈ E := by
  simp only [profileAtLevel, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall,
    mem_hilbertCompactProfileSubspace]
  rfl

theorem starProjection_mem_profileAtLevel (ρ : Representation ℂ A H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (K : Subgroup M) (J : OpenSubgroup Af) (E : Submodule ℂ (K → ℂ))
    (V : Submodule ℂ H) [V.HasOrthogonalProjection] (hV : ∀ g, ∀ x ∈ V, ρ g x ∈ V)
    (x : H) (hx : x ∈ profileAtLevel ρ hρ K J E) : V.starProjection x ∈ profileAtLevel ρ hρ K J E := by
  rw [mem_profileAtLevel] at hx ⊢
  refine ⟨fun b hb => ?_, fun ℓ => ?_⟩
  · rw [← starProjection_map_comm ρ hρ hV, hx.1 b hb]
  · simp only [← starProjection_map_comm ρ hρ hV]
    exact hx.2 (ℓ.comp V.starProjection)

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
