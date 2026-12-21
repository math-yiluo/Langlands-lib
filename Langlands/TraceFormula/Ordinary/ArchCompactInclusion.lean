import Langlands.TraceFormula.Ordinary.ArchCentral
import Langlands.TraceFormula.Ordinary.Nonarchimedean
import Langlands.Representation.RealReductive.CartanLengthGeometry

/-! # The continuous inclusion of smooth compact tests into the Schwartz space -/

noncomputable section

open TopologicalSpace Function Filter Topology
open Langlands.RealReductive Langlands.HarishChandraSchwartz
open scoped Pointwise NNReal ENNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace Arch

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

omit [Group G] [IsTopologicalGroup G] in
private theorem curve_zero {E : Set G} (hE : IsClosed E) {f : G → ℂ}
    (hf : support f ⊆ E) {x : G} (hx : x ∉ E)
    (q : ℝ → G) (hq : Continuous q) (h0 : q 0 = x) :
    deriv (fun t => f (q t)) 0 = 0 := by
  have he : (fun t => f (q t)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hq.continuousAt (x := 0) (hE.isOpen_compl.mem_nhds
      (show q 0 ∈ Eᶜ from h0.symm ▸ hx))] with t ht
    exact not_ne_iff.mp fun h => ht (hf h)
  rw [he.deriv_eq, deriv_const]

/-- Mixed invariant differentiation does not enlarge a closed support bound. -/
theorem support_mixed_subset {E : Set G} (hE : IsClosed E) {f : smooth R}
    (hf : support f.val ⊆ E) (p : Words R) :
    support (mixed R p f).val ⊆ E := by
  have h (X : R.lieAlgebra) : Continuous fun t : ℝ => R.exp (t • X) :=
    R.continuous_exp.comp (continuous_id.smul continuous_const)
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X xs ih =>
    intro x hx
    by_contra hxe
    exact hx (curve_zero hE ih hxe (fun t => x * R.exp (t • X))
      (continuous_const.mul (h X)) (by simp [R.exp_zero]))
  | nil =>
    induction r with
    | nil => exact hf
    | cons X xs ih =>
      intro x hx
      by_contra hxe
      exact hx (curve_zero hE ih hxe (fun t => R.exp (t • X) * x)
        ((h X).mul continuous_const) (by simp [R.exp_zero]))

end Arch

open Arch RealReductiveGroup CentralCharacterTestSupport

variable {Z : Subgroup G} {ζ : Z →* Circle}
    {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {π : G →* Q} {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)
    (hZ : Z ≤ Subgroup.center G) (hπ : Continuous π) (hker : π.ker = Z)

include hZ hπ hker in
/-- For fixed support modulo the center, the weight contributes a constant independent
of the function and of the two derivative words. -/
theorem exists_archCompact_bound (C : Compacts (G ⧸ Z)) (r : ℝ≥0) :
    ∃ (K : Compacts G) (M : ℝ), 0 ≤ M ∧ ∀ (f : smooth R),
      IsEquivariant Z ζ f.val → f.val ∈ supportedOver Z C → ∀ p : Words R,
      bound R (sphericalXi d ∘ π) (S.cartanLength ∘ π) (p, r) f ≤
        ENNReal.ofReal (‖(derivative R p f).restrict (K : Set G)‖ * M) := by
  let : LocallyCompactSpace G := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
    exact ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : T2Space Q := S.t2Space
  have hcl : IsClosed (Z : Set G) := by
    rw [← hker]
    exact isClosed_singleton.preimage hπ
  let : Z.Normal := Subgroup.normal_of_le_center hZ
  obtain ⟨K, hK, hC⟩ := exists_isCompact_image_superset C.isCompact
  let w : G → ℝ := fun g => (sphericalXi d (π g))⁻¹ * (1 + S.cartanLength (π g)) ^ (r : ℝ)
  have hw : Continuous w :=
    (((continuous_sphericalXi d).comp hπ).inv₀ fun g => (sphericalXi_pos d (π g)).ne').mul
      ((continuous_const.add (S.continuous_cartanLength_of_traceForm.comp hπ)).rpow_const
        fun g => Or.inl (ne_of_gt (show 0 < 1 + S.cartanLength (π g) by
          linarith [S.cartanLength_nonneg (π g)])))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨⟨K, hK⟩, max M 0, le_max_right _ _, fun f hf hs p => ?_⟩
  have hs' : support f.val ⊆ (Z : Set G) * K := by
    intro x hx
    exact mem_mul_of_mk_mem_image (hC (by by_contra h; exact hx (hs x h)))
  have hsD := support_mixed_subset R (hcl.mul_right_of_isCompact hK) hs' p
  refine iSup_le fun x => ?_
  by_cases hx : (mixed R p f).val x = 0
  · rw [hx, enorm_zero, zero_mul]
    exact bot_le
  obtain ⟨z, hz, y, hy, rfl⟩ := hsD hx
  have he := (hf.mixed R hZ p).norm_apply ⟨z, hz⟩ y
  have hzπ : π z = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hz)
  rw [weight, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), he]
  simp only [comp_apply, map_mul, hzπ, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h₁ : w y ≤ max M 0 := (le_trans (le_abs_self _) (hM y hy)).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (((derivative R p f).restrict K).norm_coe_le_norm ⟨y, hy⟩)
      (le_max_right _ _))

include hZ hπ hker in
theorem archCompact_le_schwartz :
    (archCompact R Z ζ).carrier ≤ (archSchwartz R Z ζ π d).carrier := by
  rintro f ⟨hf, he, C, hC, hs⟩
  refine ⟨he, hf, ?_⟩
  rintro ⟨p, r⟩
  obtain ⟨K, M, _, h⟩ := exists_archCompact_bound R (ζ := ζ) d hZ hπ hker ⟨C, hC⟩ r
  exact (h ⟨f, hf⟩ he (fun x hx => not_ne_iff.mp fun hn => hx (hs x hn)) p).trans_lt
    ENNReal.ofReal_lt_top

variable (ζ)

/-- Continuous inclusion without a compact-type restriction. -/
def archCompactInclusion :
    (archCompact R Z ζ).Tests →L[ℂ] (archSchwartz R Z ζ π d).Tests := by
  let j : (archCompact R Z ζ).Tests →ₗ[ℂ] (archSchwartz R Z ζ π d).Tests :=
    Submodule.inclusion (archCompact_le_schwartz R d hZ hπ hker)
  refine ⟨j, ((archCompact R Z ζ).continuous_iff j).mpr ?_⟩
  refine iSup_le fun C => coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  let N := archCompactFunctions R Z ζ ⊓ supportedOver Z C
  let : TopologicalSpace N := pieceTopology R N fun _ hf => hf.1.1
  let ι : N →ₗ[ℂ] (archCompact R Z ζ).Tests := Submodule.inclusion inf_le_left
  have hi : Continuous ι := by
    refine continuous_iff_le_induced.mpr (coinduced_le_iff_le_induced.mp ?_)
    exact le_trans (le_iSup_of_le C le_rfl) (archCompact R Z ζ).final_le
  change _ ≤ induced (j.comp ι) (archSchwartz R Z ζ π d).topology
  apply continuous_iff_le_induced.mp
  refine continuous_iff_continuousAt.mpr fun x =>
    ((archSchwartz_withSeminorms R Z ζ π d).tendsto_nhds _ _).mpr ?_
  rintro ⟨p, r⟩ ε hε
  obtain ⟨K, M, hM, h⟩ := exists_archCompact_bound R (ζ := ζ) d hZ hπ hker C r
  let D := archCompactDerivative R Z ζ p
  have hc : Continuous (fun y => ‖(D (ι y) - D (ι x)).restrict (K : Set G)‖ * M) :=
    ((ContinuousMap.continuous_restrict _).comp
      ((D.continuous.comp hi).sub continuous_const)).norm.mul continuous_const
  have hx : ‖(D (ι x) - D (ι x)).restrict (K : Set G)‖ * M < ε := by
    rw [sub_self]
    change ‖(0 : C(↥K, ℂ))‖ * M < ε
    simpa using hε
  filter_upwards [hc.continuousAt (x := x) (gt_mem_nhds hx)] with y hy
  rw [← map_sub]
  have hb := h ⟨(y - x).val, (y - x).property.1.1⟩ (y - x).property.1.2.1
    (y - x).property.2 p
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hM)] at he
  refine he.trans_lt ?_
  change ‖(D (ι (y - x))).restrict (K : Set G)‖ * M < ε
  rw [map_sub, map_sub]
  exact hy

@[simp] theorem archCompactInclusion_apply (f : (archCompact R Z ζ).Tests) (x : G) :
    archCompactInclusion R ζ d hZ hπ hker f x = f x := rfl

theorem archCompactInclusion_injective : Injective (archCompactInclusion R ζ d hZ hπ hker) :=
  fun _ _ h => TestModel.ext fun x => DFunLike.congr_fun h x

/-- Restrict the compact inclusion to tests finite under both compact actions. -/
def archHeckeToSchwartz :
    (archHecke R Z ζ).Tests →L[ℂ] (archSchwartz R Z ζ π d).Tests :=
  (archCompactInclusion R ζ d hZ hπ hker).comp (archHeckeInclusion R Z ζ)

@[simp] theorem archHeckeToSchwartz_apply (f : (archHecke R Z ζ).Tests) (x : G) :
    archHeckeToSchwartz R ζ d hZ hπ hker f x = f x := rfl

theorem archHeckeToSchwartz_injective : Injective (archHeckeToSchwartz R ζ d hZ hπ hker) :=
  (archCompactInclusion_injective R ζ d hZ hπ hker).comp (archHeckeInclusion_injective R Z ζ)

end Langlands.TraceFormula.Ordinary
