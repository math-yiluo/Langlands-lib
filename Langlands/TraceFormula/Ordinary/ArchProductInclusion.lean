import Langlands.TraceFormula.Ordinary.ArchProductHecke
import Langlands.TraceFormula.Ordinary.ArchCompactInclusion

/-! # The continuous inclusion of two-factor Hecke tests into the product Schwartz space -/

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
  {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {H : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (T : RealReductiveGroup B H)

namespace ArchProduct

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem first_apply (p : Arch.Words R) (F : smooth R T) (x : G × H) :
    (first R T p F).val x = (Arch.mixed R p (slice R T x.2 F)).val x.1 := rfl

theorem swap_apply (F : smooth R T) (x : H × G) : (swap R T F).val x = F.val x.swap := rfl

theorem slice_apply (y : H) (F : smooth R T) (g : G) : (slice R T y F).val g = F.val (g, y) := rfl

/-! ## Supports -/

theorem support_first_subset {E : Set (G × H)} (hE : IsClosed E) {F : smooth R T}
    (hF : support F.val ⊆ E) (p : Arch.Words R) : support (first R T p F).val ⊆ E := by
  intro x hx
  have hc : IsClosed {g : G | (g, x.2) ∈ E} :=
    hE.preimage (continuous_id.prodMk continuous_const)
  have hs : support (slice R T x.2 F).val ⊆ {g : G | (g, x.2) ∈ E} := fun g hg => hF hg
  exact Arch.support_mixed_subset R hc hs p hx

/-- Mixed invariant differentiation in both factors does not enlarge a closed support bound. -/
theorem support_mixed_subset {E : Set (G × H)} (hE : IsClosed E) {F : smooth R T}
    (hF : support F.val ⊆ E) (p : Arch.Words R) (q : Arch.Words T) :
    support (mixed R T p q F).val ⊆ E := by
  have hE' : IsClosed (Prod.swap ⁻¹' E : Set (H × G)) := hE.preimage continuous_swap
  have h₁ : support (swap R T F).val ⊆ Prod.swap ⁻¹' E := fun x hx => hF hx
  have h₂ := support_first_subset T R hE' h₁ q
  have h₃ : support (swap T R (first T R q (swap R T F))).val ⊆ E := by
    intro x hx
    simpa using h₂ hx
  exact support_first_subset R T hE h₃ p

/-! ## Central equivariance -/

variable {Z : Subgroup G} {ζ : Z →* Circle} {Y : Subgroup H} {η : Y →* Circle}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- The product law splits into a law in each variable. -/
theorem isEquivariant_prod_iff {F : G × H → ℂ} :
    IsEquivariant (Z.prod Y) (prodCharacter ζ η) F ↔
      (∀ (z : Z) (x : G × H), F (z.val * x.1, x.2) = (ζ z : ℂ)⁻¹ * F x) ∧
      ∀ (y : Y) (x : G × H), F (x.1, y.val * x.2) = (η y : ℂ)⁻¹ * F x := by
  constructor
  · intro h
    refine ⟨fun z x => ?_, fun y x => ?_⟩
    · have e := h ⟨(z.val, 1), z.property, Y.one_mem⟩ x
      have e₁ : (η ⟨1, Y.one_mem⟩ : ℂ) = 1 := by
        rw [show (⟨1, Y.one_mem⟩ : Y) = 1 from rfl, map_one, Circle.coe_one]
      rw [prodCharacter_apply, Circle.coe_mul, e₁, mul_one] at e
      have e₂ : ((z.val, 1) : G × H) * x = (z.val * x.1, x.2) := Prod.ext rfl (one_mul _)
      rw [← e₂]
      exact e
    · have e := h ⟨(1, y.val), Z.one_mem, y.property⟩ x
      have e₁ : (ζ ⟨1, Z.one_mem⟩ : ℂ) = 1 := by
        rw [show (⟨1, Z.one_mem⟩ : Z) = 1 from rfl, map_one, Circle.coe_one]
      rw [prodCharacter_apply, Circle.coe_mul, e₁, one_mul] at e
      have e₂ : ((1, y.val) : G × H) * x = (x.1, y.val * x.2) := Prod.ext (one_mul _) rfl
      rw [← e₂]
      exact e
  · rintro ⟨h₁, h₂⟩ z x
    have e : z.val * x = (z.val.1 * x.1, z.val.2 * x.2) := rfl
    rw [e, h₁ ⟨z.val.1, z.2.1⟩ (x.1, z.val.2 * x.2), h₂ ⟨z.val.2, z.2.2⟩ x, prodCharacter_apply,
      Circle.coe_mul, mul_inv, mul_assoc]

theorem first_equivariant_fst (hZ : Z ≤ Subgroup.center G) {F : smooth R T}
    (hF : ∀ (z : Z) (x : G × H), F.val (z.val * x.1, x.2) = (ζ z : ℂ)⁻¹ * F.val x)
    (p : Arch.Words R) (z : Z) (x : G × H) :
    (first R T p F).val (z.val * x.1, x.2) = (ζ z : ℂ)⁻¹ * (first R T p F).val x := by
  have hs : IsEquivariant Z ζ (slice R T x.2 F).val := fun z g => hF z (g, x.2)
  exact (hs.mixed R hZ p) z x.1

theorem first_equivariant_snd {F : smooth R T}
    (hF : ∀ (y : Y) (x : G × H), F.val (x.1, y.val * x.2) = (η y : ℂ)⁻¹ * F.val x)
    (p : Arch.Words R) (y : Y) (x : G × H) :
    (first R T p F).val (x.1, y.val * x.2) = (η y : ℂ)⁻¹ * (first R T p F).val x := by
  have e : slice R T (y.val * x.2) F = (η y : ℂ)⁻¹ • slice R T x.2 F :=
    Subtype.ext (funext fun g => hF y (g, x.2))
  change (Arch.mixed R p (slice R T (y.val * x.2) F)).val x.1 = _
  rw [e, map_smul]
  rfl

theorem mixed_isEquivariant (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    {F : smooth R T} (hF : IsEquivariant (Z.prod Y) (prodCharacter ζ η) F.val)
    (p : Arch.Words R) (q : Arch.Words T) :
    IsEquivariant (Z.prod Y) (prodCharacter ζ η) (mixed R T p q F).val := by
  obtain ⟨h₁, h₂⟩ := isEquivariant_prod_iff.mp hF
  have s₁ (y : Y) (x : H × G) :
      (swap R T F).val (y.val * x.1, x.2) = (η y : ℂ)⁻¹ * (swap R T F).val x := h₂ y x.swap
  have s₂ (z : Z) (x : H × G) :
      (swap R T F).val (x.1, z.val * x.2) = (ζ z : ℂ)⁻¹ * (swap R T F).val x := h₁ z x.swap
  have t₁ := first_equivariant_fst T R hY s₁ q
  have t₂ := first_equivariant_snd T R s₂ q
  let F' := swap T R (first T R q (swap R T F))
  have u₁ (z : Z) (x : G × H) : F'.val (z.val * x.1, x.2) = (ζ z : ℂ)⁻¹ * F'.val x :=
    t₂ z x.swap
  have u₂ (y : Y) (x : G × H) : F'.val (x.1, y.val * x.2) = (η y : ℂ)⁻¹ * F'.val x :=
    t₁ y x.swap
  exact isEquivariant_prod_iff.mpr
    ⟨first_equivariant_fst R T hZ u₁ p, first_equivariant_snd R T u₂ p⟩

/-! ## The bound at fixed support -/

theorem derivative_sub (p : Arch.Words R) (q : Arch.Words T) (F F' : smooth R T) :
    derivative R T p q (F - F') = derivative R T p q F - derivative R T p q F' :=
  ContinuousMap.ext fun x => by
    simp only [derivative, map_sub, Submodule.coe_sub, Pi.sub_apply, ContinuousMap.coe_mk,
      ContinuousMap.sub_apply]

variable {Ξ σ : G → ℝ} {Ψ τ : H → ℝ}

/-- Hypotheses on the weights of one factor: continuity, positivity of the spherical
weight, nonnegativity of the height and invariance under the central subgroup. -/
structure WeightData (Z : Subgroup G) (Ξ σ : G → ℝ) : Prop where
  continuous_xi : Continuous Ξ
  pos : ∀ g, 0 < Ξ g
  continuous_height : Continuous σ
  nonneg : ∀ g, 0 ≤ σ g
  xi_mul : ∀ z ∈ Z, ∀ g, Ξ (z * g) = Ξ g
  height_mul : ∀ z ∈ Z, ∀ g, σ (z * g) = σ g

omit [IsTopologicalGroup G] in
theorem WeightData.continuous {Z : Subgroup G} (h : WeightData Z Ξ σ) (r : ℝ) :
    Continuous fun g => (Ξ g)⁻¹ * (1 + σ g) ^ r :=
  (h.continuous_xi.inv₀ fun g => (h.pos g).ne').mul
    ((continuous_const.add h.continuous_height).rpow_const
      fun g => Or.inl (ne_of_gt (show 0 < 1 + σ g by linarith [h.nonneg g])))

omit [IsTopologicalGroup G] in
theorem WeightData.nonneg_weight {Z : Subgroup G} (h : WeightData Z Ξ σ) (r : ℝ) (g : G) :
    0 ≤ (Ξ g)⁻¹ * (1 + σ g) ^ r :=
  mul_nonneg (inv_nonneg.mpr (h.pos g).le)
    (Real.rpow_nonneg (by linarith [h.nonneg g]) _)

include R T in
/-- For fixed support modulo the central subgroups, the product weight contributes a
constant independent of the function and of the derivative words. -/
theorem exists_bound (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) (C : Supports Z Y) (s s' : ℝ≥0) :
    ∃ (K : Compacts (G × H)) (M : ℝ), 0 ≤ M ∧ ∀ F : smooth R T,
      IsEquivariant (Z.prod Y) (prodCharacter ζ η) F.val → F.val ∈ supported Z Y C →
      ∀ (p : Arch.Words R) (q : Arch.Words T),
      bound R T Ξ σ Ψ τ ((p, s), (q, s')) F ≤
        ENNReal.ofReal (‖(derivative R T p q F).restrict (K : Set (G × H))‖ * M) := by
  let : LocallyCompactSpace G := by
    let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
    exact ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : LocallyCompactSpace H := by
    let : ChartedSpace T.lieAlgebra H := T.expChartedSpace
    exact ChartedSpace.locallyCompactSpace T.lieAlgebra H
  let : Z.Normal := Subgroup.normal_of_le_center hZ
  let : Y.Normal := Subgroup.normal_of_le_center hY
  obtain ⟨K₁, hK₁, hC₁⟩ := CentralCharacterTestSupport.exists_isCompact_image_superset
    (Z := Z) ((TopologicalSpace.Compacts.isCompact C).image continuous_fst)
  obtain ⟨K₂, hK₂, hC₂⟩ := CentralCharacterTestSupport.exists_isCompact_image_superset
    (Z := Y) ((TopologicalSpace.Compacts.isCompact C).image continuous_snd)
  have hK : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  let wt : G × H → ℝ := fun x =>
    (Ξ x.1)⁻¹ * (1 + σ x.1) ^ (s : ℝ) * ((Ψ x.2)⁻¹ * (1 + τ x.2) ^ (s' : ℝ))
  have hw : Continuous wt :=
    ((h₁.continuous s).comp continuous_fst).mul ((h₂.continuous s').comp continuous_snd)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨⟨K₁ ×ˢ K₂, hK⟩, max M 0, le_max_right _ _, fun F hF hs p q => ?_⟩
  have hE : IsClosed (((Z : Set G) * K₁) ×ˢ ((Y : Set H) * K₂)) :=
    (hZc.mul_right_of_isCompact hK₁).prod (hYc.mul_right_of_isCompact hK₂)
  have hsF : support F.val ⊆ ((Z : Set G) * K₁) ×ˢ ((Y : Set H) * K₂) := by
    intro x hx
    have hxC : ((QuotientGroup.mk x.1 : G ⧸ Z), (QuotientGroup.mk x.2 : H ⧸ Y)) ∈
        (C : Set ((G ⧸ Z) × (H ⧸ Y))) := by
      by_contra h
      exact hx (hs x h)
    exact ⟨CentralCharacterTestSupport.mem_mul_of_mk_mem_image (hC₁ ⟨_, hxC, rfl⟩),
      CentralCharacterTestSupport.mem_mul_of_mk_mem_image (hC₂ ⟨_, hxC, rfl⟩)⟩
  have hsD := support_mixed_subset R T hE hsF p q
  have heD := mixed_isEquivariant R T hZ hY hF p q
  let : CompactSpace (K₁ ×ˢ K₂ : Set (G × H)) := isCompact_iff_compactSpace.mp hK
  refine iSup_le fun x => ?_
  by_cases hx : (mixed R T p q F).val x = 0
  · rw [hx, enorm_zero, zero_mul]
    exact bot_le
  obtain ⟨⟨z₁, hz₁, k₁, hk₁, e₁⟩, ⟨z₂, hz₂, k₂, hk₂, e₂⟩⟩ := hsD hx
  have hxk : x = (⟨(z₁, z₂), Subgroup.mem_prod.mpr ⟨hz₁, hz₂⟩⟩ : Z.prod Y).val * (k₁, k₂) :=
    Prod.ext e₁.symm e₂.symm
  have hn : ‖(mixed R T p q F).val x‖ = ‖(mixed R T p q F).val (k₁, k₂)‖ := by
    rw [hxk]
    exact heD.norm_apply _ _
  have hwx : wt x = wt (k₁, k₂) := by
    simp only [wt, ← e₁, ← e₂, h₁.xi_mul z₁ hz₁, h₁.height_mul z₁ hz₁, h₂.xi_mul z₂ hz₂,
      h₂.height_mul z₂ hz₂]
  have hwt : weight Ξ σ (s : ℝ) x.1 * weight Ψ τ (s' : ℝ) x.2 = ENNReal.ofReal (wt x) := by
    rw [weight, weight, ← ENNReal.ofReal_mul (h₁.nonneg_weight _ _)]
  rw [hwt, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), hn, hwx]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkK : ((k₁, k₂) : G × H) ∈ K₁ ×ˢ K₂ := ⟨hk₁, hk₂⟩
  have hb₁ : wt (k₁, k₂) ≤ max M 0 :=
    (le_trans (le_abs_self _) (hM _ hkK)).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left hb₁ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right
      (((derivative R T p q F).restrict (K₁ ×ˢ K₂)).norm_coe_le_norm ⟨(k₁, k₂), hkK⟩)
      (le_max_right _ _))

include R T in
/-- Two-factor Hecke functions have finite product seminorms. -/
theorem heckeFunctions_le_weighted (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) :
    heckeFunctions R T Z ζ Y η ≤ weighted R T Z ζ Y η Ξ σ Ψ τ := by
  rintro f ⟨hs, he, ⟨C, hC⟩, _⟩
  refine ⟨he, hs, ?_⟩
  rintro ⟨⟨p, s⟩, ⟨q, s'⟩⟩
  obtain ⟨K, M, _, h⟩ := exists_bound R T (ζ := ζ) (η := η) hZ hY hZc hYc h₁ h₂ C s s'
  exact (h ⟨f, hs⟩ he hC p q).trans_lt ENNReal.ofReal_lt_top

theorem continuous_derivative (p : Arch.Words R) (q : Arch.Words T) :
    Continuous[smoothTopology R T, inferInstance] (derivative R T p q) := by
  unfold smoothTopology
  exact continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)

variable (ζ η) in
/-- The continuous inclusion of two-factor Hecke tests into the product space with
weights satisfying `WeightData`. -/
def heckeInclusion (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) :
    (archHeckeProduct R T Z ζ Y η).Tests →L[ℂ] (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests := by
  let j : (archHeckeProduct R T Z ζ Y η).Tests →ₗ[ℂ] (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests :=
    Submodule.inclusion (heckeFunctions_le_weighted R T hZ hY hZc hYc h₁ h₂)
  refine ⟨j, ((archHeckeProduct R T Z ζ Y η).continuous_iff j).mpr ?_⟩
  refine iSup_le fun C => iSup_le fun E => coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  let N := heckeFunctions R T Z ζ Y η ⊓ (supported Z Y C ⊓ types R T E)
  have hN : N ≤ smooth R T := fun _ hf => hf.1.1
  let : TopologicalSpace N := pieceTopology R T N hN
  let ι : N →ₗ[ℂ] (archHeckeProduct R T Z ζ Y η).Tests := Submodule.inclusion inf_le_left
  change _ ≤ induced (j.comp ι) (schwartz R T Z ζ Y η Ξ σ Ψ τ).topology
  apply continuous_iff_le_induced.mp
  refine continuous_iff_continuousAt.mpr fun x =>
    ((withSeminorms R T Z ζ Y η Ξ σ Ψ τ).tendsto_nhds _ _).mpr ?_
  rintro ⟨⟨p, s⟩, ⟨q, s'⟩⟩ ε hε
  obtain ⟨K, M, hM, h⟩ := exists_bound R T (ζ := ζ) (η := η) hZ hY hZc hYc h₁ h₂ C s s'
  let Dd : N → C(G × H, ℂ) := fun y => derivative R T p q (Submodule.inclusion hN y)
  have hD : Continuous Dd :=
    @Continuous.comp _ _ _ (pieceTopology R T N hN) (smoothTopology R T) _ _ _
      (continuous_derivative R T p q) continuous_induced_dom
  have hc : Continuous (fun y => ‖(Dd y - Dd x).restrict (K : Set (G × H))‖ * M) :=
    ((ContinuousMap.continuous_restrict _).comp (hD.sub continuous_const)).norm.mul
      continuous_const
  have hx : ‖(Dd x - Dd x).restrict (K : Set (G × H))‖ * M < ε := by
    rw [sub_self]
    change ‖(0 : C((K : Set (G × H)), ℂ))‖ * M < ε
    simpa using hε
  filter_upwards [hc.continuousAt (x := x) (gt_mem_nhds hx)] with y hy
  rw [← map_sub]
  have hb := h (Submodule.inclusion hN (y - x)) (y - x).property.1.2.1 (y - x).property.2.1 p q
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hM)] at he
  refine he.trans_lt ?_
  change ‖(derivative R T p q (Submodule.inclusion hN (y - x))).restrict
    (K : Set (G × H))‖ * M < ε
  rw [map_sub, derivative_sub]
  exact hy

@[simp] theorem heckeInclusion_apply (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ)
    (F : (archHeckeProduct R T Z ζ Y η).Tests) (x : G × H) :
    heckeInclusion R T ζ η hZ hY hZc hYc h₁ h₂ F x = F x := rfl

theorem heckeInclusion_injective (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) :
    Injective (heckeInclusion R T ζ η hZ hY hZc hYc h₁ h₂) :=
  fun _ _ h => TestModel.ext fun x => DFunLike.congr_fun h x

/-! ## The quotient weights -/

open RealReductiveGroup in
omit [IsTopologicalGroup G] in
/-- The spherical weight and the height pulled back along a continuous homomorphism with
kernel `Z` satisfy `WeightData`. -/
theorem weightData_comp {B' : Type*} [Ring B'] [Algebra ℝ B'] [FiniteDimensional ℝ B']
    [TopologicalSpace B'] [IsModuleTopology ℝ B']
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {π : G →* Q} {S : RealReductiveGroup B' Q} (d : S.IwasawaCoordinates)
    (hπ : Continuous π) (hker : π.ker = Z) :
    WeightData Z (sphericalXi d ∘ π) (S.cartanLength ∘ π) := by
  have hz (z : G) (hz : z ∈ Z) : π z = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hz)
  exact
    { continuous_xi := (continuous_sphericalXi d).comp hπ
      pos := fun g => sphericalXi_pos d (π g)
      continuous_height := S.continuous_cartanLength_of_traceForm.comp hπ
      nonneg := fun g => S.cartanLength_nonneg (π g)
      xi_mul := fun z h g => by simp only [comp_apply, map_mul, hz z h, one_mul]
      height_mul := fun z h g => by simp only [comp_apply, map_mul, hz z h, one_mul] }

omit [IsTopologicalGroup G] in
theorem isClosed_of_ker_eq {Q : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q]
    {π : G →* Q} (hπ : Continuous π) (hker : π.ker = Z) : IsClosed (Z : Set G) := by
  rw [← hker]
  exact isClosed_singleton.preimage hπ

end ArchProduct

open ArchProduct RealReductiveGroup

variable {Z : Subgroup G} {Y : Subgroup H}
  {C : Type*} [Ring C] [Algebra ℝ C] [FiniteDimensional ℝ C]
  [TopologicalSpace C] [IsModuleTopology ℝ C]
  {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {π : G →* Q} {S : RealReductiveGroup C Q} (d : S.IwasawaCoordinates)
  {D : Type*} [Ring D] [Algebra ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace D] [IsModuleTopology ℝ D]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {ρ : H →* P} {U : RealReductiveGroup D P} (k : U.IwasawaCoordinates)

/-- The continuous inclusion of two-factor Hecke tests into the product Schwartz space of
the two quotient realizations. -/
def archHeckeProductInclusion (ζ : Z →* Circle) (η : Y →* Circle)
    (hZ : Z ≤ Subgroup.center G) (hπ : Continuous π) (hker : π.ker = Z)
    (hY : Y ≤ Subgroup.center H) (hρ : Continuous ρ) (hkerρ : ρ.ker = Y) :
    (archHeckeProduct R T Z ζ Y η).Tests →L[ℂ]
      (archSchwartzProduct R T Z ζ Y η π d ρ k).Tests :=
  let : T2Space Q := S.t2Space
  let : T2Space P := U.t2Space
  heckeInclusion R T ζ η hZ hY (isClosed_of_ker_eq hπ hker) (isClosed_of_ker_eq hρ hkerρ)
    (weightData_comp d hπ hker) (weightData_comp k hρ hkerρ)

@[simp] theorem archHeckeProductInclusion_apply (ζ : Z →* Circle) (η : Y →* Circle)
    (hZ : Z ≤ Subgroup.center G) (hπ : Continuous π) (hker : π.ker = Z)
    (hY : Y ≤ Subgroup.center H) (hρ : Continuous ρ) (hkerρ : ρ.ker = Y)
    (F : (archHeckeProduct R T Z ζ Y η).Tests) (x : G × H) :
    archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ F x = F x := rfl

theorem archHeckeProductInclusion_injective (ζ : Z →* Circle) (η : Y →* Circle)
    (hZ : Z ≤ Subgroup.center G) (hπ : Continuous π) (hker : π.ker = Z)
    (hY : Y ≤ Subgroup.center H) (hρ : Continuous ρ) (hkerρ : ρ.ker = Y) :
    Injective (archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ) :=
  fun _ _ h => TestModel.ext fun x => DFunLike.congr_fun h x

end Langlands.TraceFormula.Ordinary
