import Langlands.Stabilization.StandardModel.CompanionRealization
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.TraceFormula.TwistedDiscrete.ProfileMultiplicity
import Langlands.Representation.RealReductive.BiKFiniteTrace

/-! # Integration and finite ranges of companion tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Analysis
open Langlands.Archimedean Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.StandardModel

open Global

universe z

namespace CompanionRealization

variable {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

section Integration

variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (π : H →* (V →L[ℂ] V)) (ν : Measure H)

private theorem integrate [IsFiniteMeasureOnCompacts ν] (hπ : IsContinuousRepresentation π)
    (f : H → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ T : V →L[ℂ] V, ∀ x, Integrable (fun g => f g • π g x) ν ∧
      T x = ∫ g, f g • π g x ∂ν := by
  have horbit (x : V) : Continuous (fun g => π g x) :=
    hπ.comp (continuous_id.prodMk continuous_const)
  have hi (x : V) : Integrable (fun g => f g • π g x) ν :=
    (hf.smul (horbit x)).integrable_of_hasCompactSupport hk.smul_right
  let T : V →ₗ[ℂ] V :=
    { toFun := fun x => ∫ g, f g • π g x ∂ν
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (hi x) (hi y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply, smul_comm (f _) c, integral_smul] }
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun g : tsupport f => π g.val) (fun x => by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (horbit x).continuousOn
    exact ⟨B, fun g => hB g.val g.property⟩)
  have hn : Integrable f ν := hf.integrable_of_hasCompactSupport hk
  refine ⟨T.mkContinuousOfExistsBound ⟨(∫ g, ‖f g‖ ∂ν) * C, fun x => ?_⟩,
    fun x => ⟨hi x, rfl⟩⟩
  change ‖∫ g, f g • π g x ∂ν‖ ≤ _
  calc
    _ ≤ ∫ g, ‖f g‖ * (C * ‖x‖) ∂ν := by
      apply norm_integral_le_of_norm_le (hn.norm.mul_const _)
      filter_upwards with g
      rw [norm_smul]
      by_cases h : f g = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left ((π g).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (hC ⟨g, subset_tsupport _ h⟩) (norm_nonneg x))) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_assoc]

variable [IsTopologicalGroup H] [ν.IsMulLeftInvariant]

private theorem relations (f : H → ℂ) (T : V →L[ℂ] V) (x : V)
    (hi : Integrable (fun g => f g • π g x) ν) (he : T x = ∫ g, f g • π g x ∂ν) :
    T x ∈ SelectedTrace.translateSpace
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) ⊤ f := by
  have ht (k : H) : Integrable (fun y => f (k⁻¹ * y) • π y x) ν ∧
      π k (T x) = ∫ y, f (k⁻¹ * y) • π y x ∂ν := by
    constructor
    · have hh := ((π k).integrable_comp hi).comp_mul_left k⁻¹
      simpa only [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using hh
    · rw [he, ← (π k).integral_comp_comm hi,
        ← integral_mul_left_eq_self (fun y => f (k⁻¹ * y) • π y x) k]
      simp only [map_smul, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
  refine ⟨Submodule.mem_top, ?_⟩
  intro n c k hck
  change ∑ i, c i • π (k i) (T x) = 0
  simp_rw [fun i => (ht (k i)).2, ← integral_smul]
  have hj (i) : Integrable (fun y => c i • f ((k i)⁻¹ * y) • π y x) ν :=
    (ht (k i)).1.smul (c i)
  rw [← integral_finsetSum Finset.univ (fun i _ => hj i)]
  simp only [smul_smul, ← Finset.sum_smul, hck, zero_smul, integral_zero]

end Integration

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
    (π : AdelicGroupPoints F G →* (V →L[ℂ] V))

private theorem compact (hz : D.X = ⊥) (f : D.symmetric σ) : HasCompactSupport f.val := by
  obtain ⟨C,hC,h⟩ := f.property.1.2.1
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro x hx
  obtain ⟨y,hy,z,rfl⟩ := h x hx
  have he : z.val = 1 := Subgroup.mem_bot.mp (hz.le z.property)
  rwa [he, mul_one]

private theorem complete (L : OpenSubgroup (FiniteAdelicGroupPoints F G)) :
    CompleteSpace (fixed π L) := by
  have he : (fixed π L : Set V) = ⋂ k ∈ L, {x : V | π (ofFinite F G k) x = x} := by
    ext x
    simp only [fixed, SetLike.mem_coe, mem_fixedIn, Submodule.mem_top, true_and,
      Set.forall_mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hc : IsClosed (fixed π L : Set V) := by
    rw [he]
    exact isClosed_biInter fun k _ => isClosed_eq (π _).continuous continuous_id
  exact hc.completeSpace_coe

private theorem rangeBound (hπ : IsContinuousRepresentation π)
    (hadm : ∀ L : OpenSubgroup (FiniteAdelicGroupPoints F G), L ≤ D.Kf →
      Langlands.Archimedean.IsAdmissible (level π L) D.K) (b : D.Bound) :
    ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
      ∀ f : D.symmetric σ, D.HasBound b f.val →
        SelectedTrace.translateSpace
          (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) ⊤ f.val ≤ S := by
  let W := fixed π b.level
  have : CompleteSpace W := complete π b.level
  have : FiniteDimensional ℂ b.coeff := b.finite
  have hcont : IsContinuousRepresentation (level π b.level) := by
    apply isContinuousRepresentation_invariantSubmodule
    exact hπ.comp (((ofInfinite F G).continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨m, τ, w, _, hτ, recover⟩ := SelectedTrace.profile_intertwiners
    (level π b.level) hcont D.K b.coeff
  have := hadm b.level b.le m τ hτ
  let ev : intertwiners (level π b.level) D.K m τ →ₗ[ℂ] V :=
    { toFun := fun T => (T.val w).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ev.range, inferInstance, ?_⟩
  intro f hf x hr
  have hv : x ∈ W := by
    refine ⟨Submodule.mem_top, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    apply SelectedTrace.translateSpace_fixed hr
    intro y
    rw [← map_inv]
    exact hf.2.2.1 _ (b.level.inv_mem hk) y
  let y : W := ⟨x, hv⟩
  have hp (ℓ : W →L[ℂ] ℂ) : (fun k : D.K => ℓ (level π b.level k.val y)) ∈ b.coeff := by
    have h := SelectedTrace.translateSpace_profile hr (fun k : D.K => ofInfinite F G k.val)
      b.coeff hf.1 (ℓ ∘L W.orthogonalProjectionOnto)
    convert h using 1
    funext k
    change ℓ (level π b.level k.val y) =
      ℓ (W.orthogonalProjectionOnto (level π b.level k.val y).val)
    simp
  obtain ⟨T,hT⟩ := recover y hp
  exact ⟨T, congrArg Subtype.val hT⟩

end CompanionRealization

open CompanionRealization

theorem companionRealization : CompanionRealizationStatement.{z} := by
  intro F _ _ G _ D σ M V _ _ _ π hz hπ hadm
  let := M.measurable
  have := M.borel
  have := M.haar
  choose act hact using fun f : D.symmetric σ =>
    integrate π M.vol hπ f.val f.property.1.1.1 (compact hz f)
  have bound (b : D.Bound) : ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
      ∀ f : D.symmetric σ, D.HasBound b f.val → ∀ x, act f x ∈ S := by
    obtain ⟨S,hS,h⟩ := rangeBound (σ := σ) π hπ hadm b
    exact ⟨S,hS,fun f hf x =>
      h f hf (relations π M.vol f.val (act f) x (hact f x).1 (hact f x).2)⟩
  refine ⟨⟨hπ, act, fun f x => (hact f x).1, fun f x => (hact f x).2, ?_, bound⟩⟩
  intro f
  obtain ⟨b,hb⟩ := f.property.1.2.2.2
  obtain ⟨S,hS,h⟩ := bound b
  apply Langlands.RealReductive.isTraceClass_of_finiteDimensional_range
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  rintro _ ⟨x,rfl⟩
  exact h f hb x

end Langlands.Stabilization.StandardModel
