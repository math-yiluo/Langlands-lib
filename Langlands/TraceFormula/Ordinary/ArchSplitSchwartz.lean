import Langlands.TraceFormula.Ordinary.ArchSplitDerivative

/-! # Schwartz restriction to the norm-one subgroup -/

noncomputable section

open Filter Topology Function Langlands.RealReductive Langlands.HarishChandraSchwartz
open Langlands.RealReductive.RealReductiveGroup
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch.Split

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

section Bounds

variable {E : Type*} [TopologicalSpace E] [Zero E]

private def Controlled (p : E → ℝ≥0∞) : Prop :=
  (∀ f, p f < ⊤) ∧ Tendsto p (𝓝 0) (𝓝 0)

private theorem Controlled.mono {p q : E → ℝ≥0∞} (h : Controlled q) (hp : ∀ f, p f ≤ q f) :
    Controlled p :=
  ⟨fun f => (hp f).trans_lt (h.1 f),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2 (fun _ => zero_le) hp⟩

private theorem controlled_sum (Ξ σ : G → ℝ) (i : Words R × ℝ≥0) (c : ℂ)
    {F H : E → smooth R} (hp : Controlled fun f => bound R Ξ σ i (F f))
    (hq : Controlled fun f => bound R Ξ σ i (H f)) :
    Controlled fun f => bound R Ξ σ i (c • F f + H f) := by
  have h : Controlled (fun f => ‖c‖ₑ * bound R Ξ σ i (F f) + bound R Ξ σ i (H f)) := by
    refine ⟨fun f => ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top enorm_lt_top (hp.1 f), hq.1 f⟩, ?_⟩
    simpa only [mul_zero, zero_add] using
      (ENNReal.Tendsto.const_mul hp.2 (Or.inr (enorm_lt_top (x := c)).ne)).add hq.2
  refine h.mono fun f => ?_
  exact (bound_add R Ξ σ i _ _).trans (by rw [bound_smul])

variable (Z : Subgroup G) (χ : Z →* Circle)
    {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (π : G →* Q) {T : RealReductiveGroup B Q} (d : T.IwasawaCoordinates)

private theorem controlled_source (i : Words R × ℝ≥0) :
    Controlled fun f : (archSchwartz R Z χ π d).Tests =>
      bound R (sphericalXi d ∘ π) (T.cartanLength ∘ π) i
        (asSmooth R Z χ (sphericalXi d ∘ π) (T.cartanLength ∘ π) f) := by
  have hf (f : (archSchwartz R Z χ π d).Tests) :=
    bound_ne_top R Z χ (sphericalXi d ∘ π) (T.cartanLength ∘ π) i f
  refine ⟨fun f => lt_top_iff_ne_top.mpr (hf f), (ENNReal.tendsto_toReal_zero_iff hf).mp ?_⟩
  have h := ((archSchwartz_withSeminorms R Z χ π d).continuous_seminorm i).tendsto 0
  rw [map_zero] at h
  exact h

private theorem continuous_of_bounds {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E] [IsTopologicalAddGroup E]
    (L : E →ₗ[ℂ] (archSchwartz R Z χ π d).Tests)
    (h : ∀ i, Controlled fun f => bound R (sphericalXi d ∘ π) (T.cartanLength ∘ π) i
      (asSmooth R Z χ (sphericalXi d ∘ π) (T.cartanLength ∘ π) (L f))) : Continuous L := by
  apply continuous_of_tendsto_nhds_zero L
  refine ((archSchwartz_withSeminorms R Z χ π d).tendsto_nhds _ _).mpr fun i ε hε => ?_
  have ht := (ENNReal.tendsto_toReal_zero_iff fun f => ((h i).1 f).ne).mpr (h i).2
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with f hf
  rw [sub_zero]
  exact hf

end Bounds

variable (hR : R.IsInnerType) (ζ : R.splitComponent →* Circle) (hζ : Continuous ζ)

local notation "S" => R.zeroReductive hR
local notation "π₀" => R.zeroProjection hR

variable (d : (R.zeroReductive hR).IwasawaCoordinates)

local notation "Ξ₀" => sphericalXi d
local notation "σ₀" => RealReductiveGroup.cartanLength (R.zeroReductive hR)
local notation "U" => archSchwartz R R.splitComponent ζ (π₀) d
local notation "V" => archSchwartz (S) ⊥ 1 (MonoidHom.id R.zeroGroup) d
local notation "u₀" => asSmooth R R.splitComponent ζ (Ξ₀ ∘ π₀) (σ₀ ∘ π₀)
local notation "v₀" => asSmooth (S) ⊥ 1 (Ξ₀) (σ₀)

private theorem controlled_restrict (i : Words (S) × ℝ≥0) :
    Controlled fun f : (U).Tests => bound (S) (Ξ₀) (σ₀) i (restrictSmooth R hR (u₀ f)) := by
  rcases i with ⟨⟨l, r⟩, s⟩
  let j := ((l.map (R.zeroLieInclusion hR), r.map (R.zeroLieInclusion hR)), s)
  refine (controlled_source R R.splitComponent ζ (π₀) d j).mono fun f => ?_
  simp only [bound, mixed_restrict]
  refine iSup_le fun m => ?_
  have h := enorm_mul_weight_le_nu (Ξ := Ξ₀ ∘ π₀) (σ := σ₀ ∘ π₀) (r := s)
    (mixed R j.1 (u₀ f)).val (m : G)
  simpa only [weight, comp_apply, R.zeroProjection_zeroGroup] using! h

private theorem bound_extend_empty (φ : smooth (S)) (s : ℝ≥0) :
    bound R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) (([], []), s) (extendSmooth R hR ζ hζ φ) ≤
      bound (S) (Ξ₀) (σ₀) (([], []), s) φ := by
  change nu (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) s (extendSmooth R hR ζ hζ φ).val ≤ nu (Ξ₀) (σ₀) s φ.val
  refine iSup_le fun g => ?_
  have h : ‖(ζ (R.splitProjection hR g) : ℂ)⁻¹‖ₑ = 1 := by
    rw [← ofReal_norm, norm_inv, Circle.norm_coe, inv_one, ENNReal.ofReal_one]
  rw [extendSmooth_apply, enorm_mul, h, one_mul]
  exact enorm_mul_weight_le_nu φ.val ((π₀) g)

open private Cutoff.mixed_append_left Cutoff.mixed_append_right from
  Langlands.TraceFormula.Ordinary.ArchTruncation

private theorem controlled_left {E : Type*} [TopologicalSpace E] [Zero E] (s : ℝ≥0)
    (l : List R.lieAlgebra) {F : E → smooth (S)}
    (h : ∀ L, Controlled fun f => bound (S) (Ξ₀) (σ₀) ((L, []), s) (F f)) :
    Controlled fun f => bound R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) ((l, []), s) (extendSmooth R hR ζ hζ (F f)) := by
  obtain ⟨D, hD⟩ := exists_map_exp R (S) (R.continuous_zeroProjection hR)
  induction l using List.reverseRecOn generalizing F with
  | nil => exact (h []).mono fun f => bound_extend_empty R hR ζ hζ d (F f) s
  | append_singleton l X ih =>
    have h' (L) : Controlled fun f => bound (S) (Ξ₀) (σ₀) ((L, []), s) (left (S) (D X) (F f)) := by
      simpa only [bound, Cutoff.mixed_append_left] using h (L ++ [D X])
    have hb := controlled_sum R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) ((l, []), s) (rate R hR ζ X) (ih h)
      (ih (F := fun f => left (S) (D X) (F f)) h')
    simpa only [bound, Cutoff.mixed_append_left, left_extend R hR ζ hζ hD] using hb

private theorem controlled_mixed {E : Type*} [TopologicalSpace E] [Zero E] (s : ℝ≥0)
    (l r : List R.lieAlgebra) {F : E → smooth (S)}
    (h : ∀ L M, Controlled fun f => bound (S) (Ξ₀) (σ₀) ((L, M), s) (F f)) :
    Controlled fun f => bound R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) ((l, r), s) (extendSmooth R hR ζ hζ (F f)) := by
  obtain ⟨D, hD⟩ := exists_map_exp R (S) (R.continuous_zeroProjection hR)
  induction r using List.reverseRecOn generalizing F with
  | nil => exact controlled_left R hR ζ hζ d s l (F := F) (fun L => h L [])
  | append_singleton r X ih =>
    have h' (L M) : Controlled fun f => bound (S) (Ξ₀) (σ₀) ((L, M), s) (right (S) (D X) (F f)) := by
      simpa only [bound, Cutoff.mixed_append_right] using h L (M ++ [D X])
    have hb := controlled_sum R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) ((l, r), s) (rate R hR ζ X) (ih h)
      (ih (F := fun f => right (S) (D X) (F f)) h')
    simpa only [bound, Cutoff.mixed_append_right, right_extend R hR ζ hζ hD] using hb

private theorem controlled_extend (i : Words R × ℝ≥0) :
    Controlled fun f : (V).Tests =>
      bound R (Ξ₀ ∘ π₀) (σ₀ ∘ π₀) i (extendSmooth R hR ζ hζ (v₀ f)) := by
  rcases i with ⟨⟨l, r⟩, s⟩
  exact controlled_mixed R hR ζ hζ d s l r (F := fun f : (V).Tests => v₀ f)
    (fun L M => controlled_source (S) ⊥ 1 (MonoidHom.id R.zeroGroup) d ((L, M), s))

private theorem restrict_mem (f : (U).Tests) : (fun m : R.zeroGroup => f m) ∈ (V).carrier := by
  refine ⟨?_, (restrictSmooth R hR (u₀ f)).property, fun i => (controlled_restrict R hR ζ d i).1 f⟩
  intro z x
  simp [show z.val = 1 from z.property]

include hζ in
private theorem extend_mem (φ : (V).Tests) :
    R.extendTestFunction hR (splitCharacter R ζ) φ ∈ (U).carrier := by
  refine ⟨?_, (extendSmooth R hR ζ hζ (v₀ φ)).property,
    fun i => (controlled_extend R hR ζ hζ d i).1 φ⟩
  intro z x
  simp only [extendTestFunction, map_mul, zeroProjection_splitComponent,
    splitProjection_splitComponent, one_mul, Units.val_mul, mul_assoc, splitCharacter_apply]

/-- Restrict to the real norm-one subgroup with the quotient weights on both sides. -/
def restrictSchwartz (hζ : Continuous ζ) : (U).Tests ≃L[ℂ] (V).Tests := by
  let e : (U).Tests ≃ₗ[ℂ] (V).Tests :=
    { toFun := fun f => (V).test _ (restrict_mem R hR ζ d f)
      invFun := fun φ => (U).test _ (extend_mem R hR ζ hζ d φ)
      left_inv := fun f => by
        apply TestModel.ext
        intro g
        change R.extendTestFunction hR (splitCharacter R ζ) (fun m : R.zeroGroup => f m) g = f g
        exact ((TestModel.mem f).1 (R.splitProjection hR g) (R.zeroProjection hR g)).symm.trans
          (congrArg f (R.splitProjection_mul_zeroProjection hR g))
      right_inv := fun φ => by
        apply TestModel.ext
        intro m
        exact congrFun (R.extendTestFunction_restrict hR (splitCharacter R ζ) φ) m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e, continuous_of_bounds (S) ⊥ 1 (MonoidHom.id R.zeroGroup) d e.toLinearMap
    (controlled_restrict R hR ζ d),
    continuous_of_bounds R R.splitComponent ζ (π₀) d e.symm.toLinearMap
      (controlled_extend R hR ζ hζ d)⟩

@[simp] theorem restrictSchwartz_apply (f : (U).Tests) (m : R.zeroGroup) :
    restrictSchwartz R hR ζ d hζ f m = f (m : G) := rfl

@[simp] theorem restrictSchwartz_symm_apply (φ : (V).Tests) (g : G) :
    (restrictSchwartz R hR ζ d hζ).symm φ g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ (R.zeroProjection hR g) := rfl

end Langlands.TraceFormula.Ordinary.Arch.Split
