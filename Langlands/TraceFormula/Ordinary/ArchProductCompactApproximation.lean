import Langlands.TraceFormula.Ordinary.ArchProductAverage

/-! # Approximation of compactly supported product tests by two-factor Hecke tests -/

noncomputable section

open MeasureTheory TopologicalSpace Topology Function Set Langlands.RealReductive
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors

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
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : ChartedSpace T.lieAlgebra H := T.expChartedSpace

section Average

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace X] in
/-- A central character law survives averaging, since the central subgroups commute with
the translations. -/
theorem biAverage_mem_equivariantSpace {Z : Subgroup G} {Y : Subgroup H} (ζ : Z →* Circle)
    (η : Y →* Circle) (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (j : X → (G × G) × (H × H)) (a : X → ℂ) {f : G × H → ℂ}
    (hf : f ∈ equivariantSpace (Z.prod Y) (prodCharacter ζ η)) :
    biAverage μ j a f ∈ equivariantSpace (Z.prod Y) (prodCharacter ζ η) := by
  intro z x
  have h₁ := Subgroup.mem_center_iff.mp (hZ (Subgroup.mem_prod.mp z.2).1)
  have h₂ := Subgroup.mem_center_iff.mp (hY (Subgroup.mem_prod.mp z.2).2)
  have hc (m : X) : (((j m).1.1 * (z.val * x).1 * (j m).1.2,
      (j m).2.1 * (z.val * x).2 * (j m).2.2) : G × H) =
      z.val * ((j m).1.1 * x.1 * (j m).1.2, (j m).2.1 * x.2 * (j m).2.2) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul]
      rw [← mul_assoc ((j m).1.1), h₁]
      simp only [mul_assoc]
    · simp only [Prod.snd_mul]
      rw [← mul_assoc ((j m).2.1), h₂]
      simp only [mul_assoc]
  show ∫ m, a m * f ((j m).1.1 * (z.val * x).1 * (j m).1.2,
      (j m).2.1 * (z.val * x).2 * (j m).2.2) ∂μ =
    (prodCharacter ζ η z : ℂ)⁻¹ *
      ∫ m, a m * f ((j m).1.1 * x.1 * (j m).1.2, (j m).2.1 * x.2 * (j m).2.2) ∂μ
  rw [← integral_const_mul]
  congr 1
  funext m
  rw [hc m, hf z]
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace X] in
/-- A nonzero value of the average comes from a nonzero value of the function. -/
theorem exists_ne_zero_of_biAverage_ne_zero (j : X → (G × G) × (H × H)) (a : X → ℂ)
    {f : G × H → ℂ} {x : G × H} (h : biAverage μ j a f x ≠ 0) :
    ∃ m, f ((j m).1.1 * x.1 * (j m).1.2, (j m).2.1 * x.2 * (j m).2.2) ≠ 0 := by
  by_contra hc
  simp only [ne_eq, not_exists, not_not] at hc
  exact h (by simp [biAverage, hc])

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

theorem integrable_biAverage (j : C(X, (G × G) × (H × H))) (a : C(X, ℂ)) {f : G × H → ℂ}
    (hf : Continuous f) (x : G × H) :
    Integrable (fun m => a m * f ((j m).1.1 * x.1 * (j m).1.2,
      (j m).2.1 * x.2 * (j m).2.2)) μ := by
  have hj := j.continuous
  have hc : Continuous (fun m => a m * f ((j m).1.1 * x.1 * (j m).1.2,
      (j m).2.1 * x.2 * (j m).2.2)) :=
    a.continuous.mul (hf.comp
      ((((continuous_fst.comp (continuous_fst.comp hj)).mul continuous_const).mul
        (continuous_snd.comp (continuous_fst.comp hj))).prodMk
      (((continuous_fst.comp (continuous_snd.comp hj)).mul continuous_const).mul
        (continuous_snd.comp (continuous_snd.comp hj)))))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average is linear in the weight. -/
def biAverageLinear (j : C(X, (G × G) × (H × H))) {f : G × H → ℂ} (hf : Continuous f) :
    C(X, ℂ) →ₗ[ℂ] (G × H → ℂ) where
  toFun a := biAverage μ j a f
  map_add' a b := funext fun x => by
    simp only [biAverage, ContinuousMap.add_apply, add_mul, Pi.add_apply]
    exact integral_add (integrable_biAverage μ j a hf x) (integrable_biAverage μ j b hf x)
  map_smul' c a := funext fun x => by
    simp only [biAverage, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, Pi.smul_apply,
      RingHom.id_apply]
    exact integral_const_mul c _

end Average

/-- The parameter map `((k₁, k₂), (l₁, l₂)) ↦ ((k₁⁻¹, k₂), (l₁⁻¹, l₂))` of the two-sided
averages over the maximal compact subgroups. -/
def pairMap : C(Pair R × Pair T, (G × G) × (H × H)) where
  toFun m := (((m.1.1 : G)⁻¹, (m.1.2 : G)), ((m.2.1 : H)⁻¹, (m.2.2 : H)))
  continuous_toFun :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inv).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem pairMap_one : pairMap R T 1 = ((1, 1), (1, 1)) := by
  simp [pairMap]

/-- Translating an average on both sides in both factors translates its weight. -/
theorem biAverage_translate [MeasurableSpace (Pair R × Pair T)]
    [MeasurableMul (Pair R × Pair T)] (μ : Measure (Pair R × Pair T)) [μ.IsMulLeftInvariant]
    (a : C(Pair R × Pair T, ℂ)) (f : G × H → ℂ) (p : Pair R × Pair T) (x : G × H) :
    biAverage μ (pairMap R T) a f
        ((p.1.1 : G) * x.1 * (p.1.2 : G), (p.2.1 : H) * x.2 * (p.2.2 : H)) =
      biAverage μ (pairMap R T)
        (leftRegular (((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T)⁻¹ a) f x := by
  simp only [biAverage, leftRegular_apply, inv_inv]
  rw [← integral_mul_left_eq_self _ (((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T)]
  congr 1
  funext m
  have e : (((pairMap R T ((((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T) * m)).1.1 *
      ((p.1.1 : G) * x.1 * (p.1.2 : G)) *
        (pairMap R T ((((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T) * m)).1.2,
      (pairMap R T ((((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T) * m)).2.1 *
      ((p.2.1 : H) * x.2 * (p.2.2 : H)) *
        (pairMap R T ((((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T) * m)).2.2) :
        G × H) =
      ((pairMap R T m).1.1 * x.1 * (pairMap R T m).1.2,
        (pairMap R T m).2.1 * x.2 * (pairMap R T m).2.2) := by
    simp only [pairMap, ContinuousMap.coe_mk, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul,
      InvMemClass.coe_inv]
    refine Prod.ext ?_ ?_ <;> group
  rw [e]

/-- Averages against weights of finite translation span have finite compact types. -/
theorem biAverage_mem_types [MeasurableSpace (Pair R × Pair T)]
    [OpensMeasurableSpace (Pair R × Pair T)] [MeasurableMul (Pair R × Pair T)]
    (μ : Measure (Pair R × Pair T)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {a : C(Pair R × Pair T, ℂ)} (ha : a ∈ finiteWeights (K := Pair R × Pair T))
    {f : G × H → ℂ} (hf : Continuous f) :
    ∃ E, biAverage μ (pairMap R T) a f ∈ types R T E := by
  let L := biAverageLinear μ (pairMap R T) hf
  let W := (orbitSpan leftRegular a).map L
  have hW : W.FG := (Module.Finite.iff_fg.mp ha).map _
  have hrow (p : Pair R × Pair T) : (fun x : G × H => biAverage μ (pairMap R T) a f
      ((p.1.1 : G) * x.1 * (p.1.2 : G), (p.2.1 : H) * x.2 * (p.2.2 : H))) ∈ W := by
    have e : (fun x : G × H => biAverage μ (pairMap R T) a f
        ((p.1.1 : G) * x.1 * (p.1.2 : G), (p.2.1 : H) * x.2 * (p.2.2 : H))) =
        L (leftRegular (((p.1.1, p.1.2⁻¹), (p.2.1, p.2.2⁻¹)) : Pair R × Pair T)⁻¹ a) :=
      funext fun x => biAverage_translate R T μ a f p x
    rw [e]
    exact Submodule.mem_map_of_mem (action_mem_orbitSpan _ _ _)
  obtain ⟨E, hE, hmem⟩ := Arch.finiteRows (fun (p : Pair R × Pair T) (x : G × H) =>
    biAverage μ (pairMap R T) a f
      ((p.1.1 : G) * x.1 * (p.1.2 : G), (p.2.1 : H) * x.2 * (p.2.2 : H))) W hW hrow
  exact ⟨⟨E, hE⟩, hmem⟩

/-- All mixed derivatives of a function in a smooth subspace, as one tuple. -/
def jet (M : Submodule ℂ (G × H → ℂ)) (hM : M ≤ smooth R T) (g : M) :
    Arch.Words R × Arch.Words T → C(G × H, ℂ) :=
  fun i => derivative R T i.1 i.2 (Submodule.inclusion hM g)

/-- The piece topology is the topology of compact-open convergence of all mixed derivatives
at once. -/
theorem isInducing_jet (M : Submodule ℂ (G × H → ℂ)) (hM : M ≤ smooth R T) :
    @IsInducing M (Arch.Words R × Arch.Words T → C(G × H, ℂ)) (pieceTopology R T M hM) _
      (jet R T M hM) := by
  refine @IsInducing.mk M _ (pieceTopology R T M hM) _ _ ?_
  rw [induced_to_pi, iInf_prod]
  simp only [pieceTopology, smoothTopology, induced_iInf, induced_compose]
  rfl

variable {Z : Subgroup G} {ζ : Z →* Circle} {Y : Subgroup H} {η : Y →* Circle}
  {Ξ σ : G → ℝ} {Ψ τ : H → ℝ}

variable (ζ η) in
/-- Smooth equivariant functions supported over a fixed compact subset of the product of
the quotients. -/
def piece (C : Supports Z Y) : Submodule ℂ (G × H → ℂ) :=
  smooth R T ⊓ (equivariantSpace (Z.prod Y) (prodCharacter ζ η) ⊓ supported Z Y C)

theorem piece_le_smooth (C : Supports Z Y) : piece R T ζ η C ≤ smooth R T := fun _ h => h.1

theorem piece_le_weighted (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) (C : Supports Z Y) :
    piece R T ζ η C ≤ weighted R T Z ζ Y η Ξ σ Ψ τ := by
  rintro f ⟨hs, he, hC⟩
  refine ⟨he, hs, ?_⟩
  rintro ⟨⟨p, s⟩, ⟨q, s'⟩⟩
  obtain ⟨K, M, _, h⟩ := exists_bound R T (ζ := ζ) (η := η) hZ hY hZc hYc h₁ h₂ C s s'
  exact (h ⟨f, hs⟩ he hC p q).trans_lt ENNReal.ofReal_lt_top

/-- On a fixed support the product seminorms are controlled by the piece topology. -/
theorem continuous_piece (hZ : Z ≤ Subgroup.center G) (hY : Y ≤ Subgroup.center H)
    (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ) (C : Supports Z Y) :
    Continuous[pieceTopology R T _ (piece_le_smooth R T (ζ := ζ) (η := η) C),
      (schwartz R T Z ζ Y η Ξ σ Ψ τ).topology]
      ((Submodule.inclusion (piece_le_weighted R T hZ hY hZc hYc h₁ h₂ C) :
        piece R T ζ η C →ₗ[ℂ] (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests) :
          piece R T ζ η C → (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests) := by
  let N := piece R T ζ η C
  have hN : N ≤ smooth R T := piece_le_smooth R T C
  let : TopologicalSpace N := pieceTopology R T N hN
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
  have hb := h (Submodule.inclusion hN (y - x)) (y - x).property.2.1 (y - x).property.2.2 p q
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hM)] at he
  refine he.trans_lt ?_
  change ‖(derivative R T p q (Submodule.inclusion hN (y - x))).restrict
    (K : Set (G × H))‖ * M < ε
  rw [map_sub, derivative_sub]
  exact hy

/-- Every product test supported over a compact subset of the quotients is a limit of
two-factor Hecke tests. -/
theorem mem_closure_range_heckeInclusion (hZ : Z ≤ Subgroup.center G)
    (hY : Y ≤ Subgroup.center H) (hZc : IsClosed (Z : Set G)) (hYc : IsClosed (Y : Set H))
    (h₁ : WeightData Z Ξ σ) (h₂ : WeightData Y Ψ τ)
    (F : (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests) (C : Supports Z Y)
    (hC : (F : G × H → ℂ) ∈ supported Z Y C) :
    F ∈ closure (range (heckeInclusion R T ζ η hZ hY hZc hYc h₁ h₂)) := by
  classical
  have : T2Space G := R.t2Space
  have : T2Space H := T.t2Space
  let : MeasurableSpace (Pair R × Pair T) := borel _
  have : BorelSpace (Pair R × Pair T) := ⟨rfl⟩
  let : Z.Normal := Subgroup.normal_of_le_center hZ
  let : Y.Normal := Subgroup.normal_of_le_center hY
  let μ : Measure (Pair R × Pair T) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have h := Measure.haarMeasure_self (G := Pair R × Pair T) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩
  have hF : (F : G × H → ℂ) ∈ weighted R T Z ζ Y η Ξ σ Ψ τ := TestModel.mem F
  obtain ⟨heq, hsm, -⟩ := hF
  set f : G × H → ℂ := ⇑F
  let Fs : smooth R T := ⟨f, hsm⟩
  have hfc : Continuous f := ((mem_smooth R T).mp hsm).continuous
  let j := pairMap R T
  -- the enlarged compact support
  let q : (Pair R × Pair T) × ((G ⧸ Z) × (H ⧸ Y)) → (G ⧸ Z) × (H ⧸ Y) := fun m =>
    ((QuotientGroup.mk (m.1.1.1 : G) : G ⧸ Z) * m.2.1 * (QuotientGroup.mk (m.1.1.2 : G))⁻¹,
      (QuotientGroup.mk (m.1.2.1 : H) : H ⧸ Y) * m.2.2 * (QuotientGroup.mk (m.1.2.2 : H))⁻¹)
  have hq : Continuous q := by
    have a₁ : Continuous fun m : (Pair R × Pair T) × ((G ⧸ Z) × (H ⧸ Y)) =>
        (QuotientGroup.mk (m.1.1.1 : G) : G ⧸ Z) :=
      QuotientGroup.continuous_mk.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
    have a₂ : Continuous fun m : (Pair R × Pair T) × ((G ⧸ Z) × (H ⧸ Y)) =>
        (QuotientGroup.mk (m.1.1.2 : G) : G ⧸ Z) :=
      QuotientGroup.continuous_mk.comp
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
    have b₁ : Continuous fun m : (Pair R × Pair T) × ((G ⧸ Z) × (H ⧸ Y)) =>
        (QuotientGroup.mk (m.1.2.1 : H) : H ⧸ Y) :=
      QuotientGroup.continuous_mk.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have b₂ : Continuous fun m : (Pair R × Pair T) × ((G ⧸ Z) × (H ⧸ Y)) =>
        (QuotientGroup.mk (m.1.2.2 : H) : H ⧸ Y) :=
      QuotientGroup.continuous_mk.comp
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    exact ((a₁.mul (continuous_fst.comp continuous_snd)).mul a₂.inv).prodMk
      ((b₁.mul (continuous_snd.comp continuous_snd)).mul b₂.inv)
  let C' : Supports Z Y := ⟨q '' (univ ×ˢ (C : Set ((G ⧸ Z) × (H ⧸ Y)))),
    (isCompact_univ.prod C.isCompact).image hq⟩
  have hmem (m : Pair R × Pair T) (x : G × H)
      (hx : f ((j m).1.1 * x.1 * (j m).1.2, (j m).2.1 * x.2 * (j m).2.2) ≠ 0) :
      ((QuotientGroup.mk x.1 : G ⧸ Z), (QuotientGroup.mk x.2 : H ⧸ Y)) ∈
        (C' : Set ((G ⧸ Z) × (H ⧸ Y))) := by
    refine ⟨(m, ((QuotientGroup.mk ((j m).1.1 * x.1 * (j m).1.2) : G ⧸ Z),
      (QuotientGroup.mk ((j m).2.1 * x.2 * (j m).2.2) : H ⧸ Y))), ⟨mem_univ _, ?_⟩, ?_⟩
    · by_contra h
      exact hx (hC _ h)
    · simp only [q, j, pairMap, ContinuousMap.coe_mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      refine Prod.ext ?_ ?_ <;> group
  -- the piece over the enlarged support
  let P := piece R T ζ η C'
  have hP : P ≤ smooth R T := piece_le_smooth R T C'
  let : TopologicalSpace P := pieceTopology R T P hP
  have hf₀ : f ∈ P := ⟨hsm, heq, fun x hx => by
    by_contra h
    exact hx (hmem 1 x (by simpa [j, pairMap_one] using h))⟩
  let f₀ : P := ⟨f, hf₀⟩
  obtain ⟨hcont, hcalc⟩ := biAverage_calculus R T μ j Fs
  choose hsa hda using hcalc
  have hβ (a : C(Pair R × Pair T, ℂ)) : biAverage μ j a f ∈ P := by
    refine ⟨hsa a, biAverage_mem_equivariantSpace μ ζ η hZ hY j a heq, fun x hx => ?_⟩
    by_contra h
    obtain ⟨m, hm⟩ := exists_ne_zero_of_biAverage_ne_zero μ j a h
    exact hx (hmem m x hm)
  let β : finiteWeights (K := Pair R × Pair T) → P := fun a => ⟨_, hβ a⟩
  let Fk : Arch.Words R × Arch.Words T → C((Pair R × Pair T) × (G × H), ℂ) := fun i =>
    ⟨fun z => fam (opFst R i.1 ∘ opSnd T i.2) (biTranslate f) (z.2, j z.1), hcont i.1 i.2⟩
  -- approximation in the piece
  have hcl : f₀ ∈ closure (range β) := by
    rw [(isInducing_jet R T P hP).closure_eq_preimage_closure_image]
    have h0 : jet R T P hP f₀ = fun i => (Fk i).curry 1 :=
      funext fun i => ContinuousMap.ext fun x => by
        change (mixed R T i.1 i.2 Fs).val x =
          fam (opFst R i.1 ∘ opSnd T i.2) (biTranslate f) (x, j 1)
        rw [show j 1 = ((1, 1), (1, 1)) from pairMap_one R T]
        exact (fam_biTranslate_one R T Fs i.1 i.2 x).symm
    have h1 : (fun a i => Arch.kernelAverage μ (Fk i) a) ''
        (finiteWeights (K := Pair R × Pair T) : Set C(Pair R × Pair T, ℂ)) ⊆
          jet R T P hP '' range β := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨β ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, funext fun i => ContinuousMap.ext fun x => ?_⟩
      change (mixed R T i.1 i.2 ⟨_, hsa a⟩).val x = _
      rw [hda a i.1 i.2]
      rfl
    rw [mem_preimage, h0]
    exact closure_mono h1 (Arch.mem_closure_finite_kernelAverage μ Fk)
  -- pass to the product Schwartz space
  let ι : P → (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests :=
    Submodule.inclusion (piece_le_weighted R T hZ hY hZc hYc h₁ h₂ C')
  have hι : Continuous ι := continuous_piece R T hZ hY hZc hYc h₁ h₂ C'
  have hrange : ι '' range β ⊆ range (heckeInclusion R T ζ η hZ hY hZc hYc h₁ h₂) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨E, hE⟩ := biAverage_mem_types R T μ a.2 hfc
    exact ⟨(archHeckeProduct R T Z ζ Y η).test (biAverage μ j a f)
      ⟨hsa a, (hβ a).2.1, ⟨C', (hβ a).2.2⟩, E, hE⟩, rfl⟩
  have hι₀ : ι f₀ = F := rfl
  rw [← hι₀]
  exact closure_mono hrange (mem_closure_image hι.continuousAt hcl)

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

/-- Every product Schwartz test supported over a compact subset of the two quotients lies in
the closure of the two-factor Hecke tests. -/
theorem mem_closure_range_archHeckeProductInclusion (ζ : Z →* Circle) (η : Y →* Circle)
    (hZ : Z ≤ Subgroup.center G) (hπ : Continuous π) (hker : π.ker = Z)
    (hY : Y ≤ Subgroup.center H) (hρ : Continuous ρ) (hkerρ : ρ.ker = Y)
    (F : (archSchwartzProduct R T Z ζ Y η π d ρ k).Tests)
    (hF : ∃ C, (F : G × H → ℂ) ∈ supported Z Y C) :
    F ∈ closure (range (archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ)) := by
  let : T2Space Q := S.t2Space
  let : T2Space P := U.t2Space
  obtain ⟨C, hC⟩ := hF
  exact mem_closure_range_heckeInclusion R T hZ hY (isClosed_of_ker_eq hπ hker)
    (isClosed_of_ker_eq hρ hkerρ) (weightData_comp d hπ hker) (weightData_comp k hρ hkerρ) F C hC

end Langlands.TraceFormula.Ordinary
