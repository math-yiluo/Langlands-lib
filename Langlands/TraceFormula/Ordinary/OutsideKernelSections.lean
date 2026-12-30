import Langlands.TraceFormula.Ordinary.OutsideKernelIntegrated
import Langlands.TraceFormula.Ordinary.InducingSections

/-! # The compact picture of scalar induction with values in a Levi model -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

universe v

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (w : C(M, ℂ))
  [MeasurableSpace G] [BorelSpace G]
  (dk : Measure I.K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

omit [IsTopologicalGroup G] in
theorem embedSection_injective : Function.Injective (embedSection I w dk) := by
  intro φ ψ h
  let k : C(I.K, G) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : φ.val.comp k = ψ.val.comp k :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) dk (congrArg Subtype.val h)
  apply Subtype.ext
  ext g
  obtain ⟨m, u, hu, y, hy, rfl⟩ := I.factor g
  have hy' : φ.val y = ψ.val y := DFunLike.congr_fun he ⟨y, hy⟩
  have hφ : Covariant I w φ.val := φ.property
  have hψ : Covariant I w ψ.val := ψ.property
  exact (hφ m ⟨u, hu⟩ y).trans ((congrArg (w m * ·) hy').trans (hψ m ⟨u, hu⟩ y).symm)

/-- Recover a section on the full group from its compact restriction class. -/
def recover : (embedSection I w dk).range ≃ₗ[ℂ] sections I w :=
  (LinearEquiv.ofInjective _ (embedSection_injective I w dk)).symm

omit [IsTopologicalGroup G] in
theorem embed_recover (v : (embedSection I w dk).range) :
    embedSection I w dk (recover I w dk v) = v.val :=
  congrArg Subtype.val ((recover I w dk).symm_apply_apply v)

variable (hn : ∀ g φ, Covariant I w φ →
  ‖restrictSection I dk (rightShift g φ)‖ = ‖restrictSection I dk φ‖)

theorem stable_range (g : G) (v : (embedSection I w dk).range) :
    induced I w dk hn g v.val ∈ (embedSection I w dk).range := by
  refine ⟨shift I w g (recover I w dk v), ?_⟩
  rw [← induced_embed I w dk hn, embed_recover]

theorem recover_translate (g : G) (v : (embedSection I w dk).range) :
    recover I w dk ⟨induced I w dk hn g v.val, stable_range I w dk hn g v⟩ =
      shift I w g (recover I w dk v) := by
  apply embedSection_injective I w dk
  rw [embed_recover, ← induced_embed I w dk hn, embed_recover]

variable {N : Type} [Group N] [TopologicalSpace N] (j : N →* M) (π : UnitaryClass.{0,v} N)

/-- Scalar sections valued along the distinguished unit vector of the Levi model. -/
def sectionEval : (embedSection I w dk).range →ₗ[ℂ] (G → π.model.P.space) where
  toFun v g := (recover I w dk v).val g • π.model.P.point
  map_add' v z := by
    funext g
    simp only [map_add, Submodule.coe_add, ContinuousMap.add_apply, add_smul, Pi.add_apply]
  map_smul' c v := by
    funext g
    simp only [map_smul, Submodule.coe_smul_of_tower, ContinuousMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, mul_smul, Pi.smul_apply]

omit [IsTopologicalGroup G] in
theorem sectionEval_injective : Function.Injective (sectionEval I w dk π) := by
  intro a b h
  have hp : π.model.P.point ≠ 0 := norm_ne_zero_iff.mp
    (by rw [π.model.P.norm_point]; exact one_ne_zero)
  apply (recover I w dk).injective
  apply Subtype.ext
  ext g
  exact smul_left_injective ℂ hp (congrFun h g)

variable (hπ : ∀ n v, π.model.act n v = w (j n) • v)

/-- The compact picture as inducing sections along a homomorphism to the Levi. -/
def realization : InducingSections.{0,v} (I.i.toMonoidHom.comp j) π where
  E := picture I w dk
  ρ := induced I w dk hn
  norm := norm_induced I w dk hn
  continuous := continuous_induced I w dk hn
  sections := (embedSection I w dk).range
  dense := dense_embedSection I w dk
  stable := stable_range I w dk hn
  eval := sectionEval I w dk π
  injective := sectionEval_injective I w dk π
  translate g v x := by
    change (recover I w dk ⟨_, stable_range I w dk hn g v⟩).val x • π.model.P.point = _
    rw [recover_translate]
    rfl
  covariance n v x := by
    rw [hπ]
    have h := (show Covariant I w (recover I w dk v).val from
      (recover I w dk v).property) (j n) 1 x
    rw [Subgroup.coe_one, mul_one] at h
    change (recover I w dk v).val (I.i (j n) * x) • π.model.P.point =
      w (j n) • ((recover I w dk v).val x • π.model.P.point)
    rw [h, mul_smul]

theorem realization_action [SecondCountableTopology G] (dg : Measure G)
    [IsFiniteMeasureOnCompacts dg] (f : C_c(G, ℂ)) :
    (realization I w dk hn j π hπ).action dg f = integrated I w dk hn dg f := by
  apply ContinuousLinearMap.ext
  intro x
  exact (InducingSections.action_apply _ dg f x).trans
    (integrated_apply I w dk hn dg f x).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
