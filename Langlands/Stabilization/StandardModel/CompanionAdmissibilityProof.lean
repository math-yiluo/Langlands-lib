import Langlands.Stabilization.StandardModel.CompanionAdmissibility
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.TraceFormula.TwistedDiscrete.ProfileMultiplicity

/-! # Finite range from the level and the left compact profile -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Analysis
open Langlands.Archimedean Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.StandardModel

open Global

universe z

namespace FiniteLevel

section Integrated

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (U : TestAction.{z} M Q)

private theorem translate (f : Q) (x : U.V) (k : H) : by
    letI := M.measurable
    exact Integrable (fun y => f.val (k⁻¹ * y) • U.π y x) M.vol ∧
      U.π k (U.act f x) = ∫ y, f.val (k⁻¹ * y) • U.π y x ∂M.vol := by
  let := M.measurable
  have := M.borel
  have := M.haar
  have hi := (U.π k).integrable_comp (U.integrable f x)
  constructor
  · have hh := hi.comp_mul_left k⁻¹
    simpa only [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using hh
  · rw [U.integrated, ← (U.π k).integral_comp_comm (U.integrable f x),
        ← integral_mul_left_eq_self (fun y => f.val (k⁻¹ * y) • U.π y x) k]
    simp only [map_smul, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]

private theorem relations (f : Q) (x : U.V) :
    U.act f x ∈ SelectedTrace.translateSpace U.algebraic ⊤ f.val := by
  let := M.measurable
  refine ⟨Submodule.mem_top, ?_⟩
  intro n c k hck
  change ∑ i, c i • U.π (k i) (U.act f x) = 0
  simp_rw [fun i => (translate U f x (k i)).2, ← integral_smul]
  have hi (i) : Integrable (fun y => c i • f.val ((k i)⁻¹ * y) • U.π y x) M.vol :=
    (translate U f x (k i)).1.smul (c i)
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [smul_smul, ← Finset.sum_smul, hck, zero_smul, integral_zero]

end Integrated

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {M : HaarData (AdelicGroupPoints F G)} {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
    (U : TestAction.{z} M (D.symmetric σ)) (L : OpenSubgroup (FiniteAdelicGroupPoints F G))

private theorem complete : CompleteSpace (vectors U L) := by
  have he : (vectors U L : Set U.V) =
      ⋂ k ∈ L, {x : U.V | U.π (ofFinite F G k) x = x} := by
    ext x
    simp only [vectors, SetLike.mem_coe, mem_fixedIn, Submodule.mem_top, true_and,
      Set.forall_mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hc : IsClosed (vectors U L : Set U.V) := by
    rw [he]
    exact isClosed_biInter fun k _ => isClosed_eq (U.π _).continuous continuous_id
  exact hc.completeSpace_coe

private theorem action_continuous : IsContinuousRepresentation (action U L) := by
  apply isContinuousRepresentation_invariantSubmodule
  exact U.continuous.comp (((ofInfinite F G).continuous.comp continuous_fst).prodMk continuous_snd)

end FiniteLevel

open FiniteLevel

theorem companionAdmissibility : CompanionAdmissibilityStatement.{z} := by
  intro F _ _ G _ D σ M U hadm b
  let V := vectors U b.level
  have : CompleteSpace V := FiniteLevel.complete U b.level
  have : FiniteDimensional ℂ b.coeff := b.finite
  obtain ⟨m, τ, w, _, hτ, recover⟩ := SelectedTrace.profile_intertwiners
    (action U b.level) (action_continuous U b.level) D.K b.coeff
  have := hadm b.level b.le m τ hτ
  let ev : intertwiners (action U b.level) D.K m τ →ₗ[ℂ] U.V :=
    { toFun := fun T => (T.val w).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ev.range, inferInstance, ?_⟩
  intro f hf x
  have hr := relations U f x
  have hv : U.act f x ∈ V := by
    refine ⟨Submodule.mem_top, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    apply SelectedTrace.translateSpace_fixed hr
    intro y
    rw [← map_inv]
    exact hf.2.2.1 _ (b.level.inv_mem hk) y
  let y : V := ⟨U.act f x, hv⟩
  have hp (ℓ : V →L[ℂ] ℂ) : (fun k : D.K => ℓ (action U b.level k.val y)) ∈ b.coeff := by
    have h := SelectedTrace.translateSpace_profile hr (fun k : D.K => ofInfinite F G k.val)
      b.coeff hf.1 (ℓ ∘L V.orthogonalProjectionOnto)
    convert h using 1
    funext k
    change ℓ (action U b.level k.val y) =
      ℓ (V.orthogonalProjectionOnto (action U b.level k.val y).val)
    simp
  obtain ⟨T,hT⟩ := recover y hp
  exact ⟨T, congrArg Subtype.val hT⟩

end Langlands.Stabilization.StandardModel
