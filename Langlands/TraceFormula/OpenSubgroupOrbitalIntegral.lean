import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.TraceFormula.TwistedOrbital

/-!
# Orbital integrals on an open normal subgroup of index at most two

Let `U` be an open subgroup of a locally compact second countable Hausdorff group `G`, of index
at most two, and let `δ ∈ U`. The centralizer `G_δ` of `δ` in `G` meets `U` in the centralizer
`U_δ` of `δ` in `U`. Given compatible quotient measures on `G_δ \ G` and on `U_δ \ U`, for
the restriction to `U` of the measure on `G` and the restriction to `U_δ` of the Haar measure
on `G_δ`, the `G`-orbital integral of `f` at `δ` is

* the `U`-orbital integral of `f` at `δ` when `U = G` (`orbitalIntegral_eq_of_forall_mem`) or
  when `G_δ` contains an element `h₁ ∉ U` (`orbitalIntegral_eq_of_centralizer_not_le`), and
* the sum of the `U`-orbital integrals at `δ` of `f` and of `u ↦ f (g⁻¹ u g)` when
  `G_δ ⊆ U` and `g ∉ U` (`orbitalIntegral_eq_add_of_centralizer_le`).

In each case the image of the measure on `U_δ \ U` (sum of two images in the last case) on
`G_δ \ G` satisfies the Weil integration formula, so it is the given compatible measure
(`IsCompatible.eq_of_integral_quotientAverageReal`).
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Topology Set
open scoped CompactlySupported ENNReal

universe u

section Regularity

/-- On a locally compact second countable Hausdorff space every measure that is finite on
compact sets is regular. -/
theorem regular_of_isFiniteMeasureOnCompacts {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] : ν.Regular :=
  inferInstance

/-- The space of left cosets of a subgroup of a second countable topological group is second
countable. -/
theorem leftQuotient_secondCountableTopology {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology (LeftQuotient H) :=
  TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap H).isOpenMap

/-- The pushforward of a measure finite on compact sets along a closed embedding is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_map_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {e : X → Y} (he : IsClosedEmbedding e) (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (ν.map e) where
  lt_top_of_isCompact K hK := by
    rw [map_apply he.continuous.measurable hK.measurableSet]
    exact (he.isProperMap.isCompact_preimage hK).measure_lt_top

theorem isFiniteMeasureOnCompacts_add {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν₁ ν₂ : Measure X) [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂] :
    IsFiniteMeasureOnCompacts (ν₁ + ν₂) where
  lt_top_of_isCompact K hK := by
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩

end Regularity

section Uniqueness

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {H : Subgroup G} (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

omit [BorelSpace G] in
include hH in
/-- A regular measure on `H \ G` satisfying the Weil formula for the real compactly supported
continuous functions is the compatible quotient measure. -/
theorem IsCompatible.eq_of_integral_quotientAverageReal {μG : Measure G} {μH : Measure H}
    [IsMulRightInvariant μH] [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure]
    {ν ν' : Measure (LeftQuotient H)} (hν : IsCompatible H μG μH ν) [ν'.Regular]
    (h : ∀ f : C_c(G, ℝ), (∫ q, quotientAverageReal H μH f q ∂ν') = ∫ g, f g ∂μG) :
    ν' = ν := by
  have := leftQuotient_t2Space H hH
  have := leftQuotient_locallyCompactSpace (G := G) H
  have : ν.Regular := hν.regular
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  obtain ⟨f, hf, -⟩ := exists_positiveLifting_of_isMulRightInvariant H hH μH φ
  have havg : quotientAverageReal H μH f = φ := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => exact hf g
  rw [← havg, h f, hν.integral_quotientAverageReal f f.continuous f.hasCompactSupport]

end Uniqueness

section SubgroupQuotient

variable {G : Type u} [Group G]
variable (U : Subgroup G) (K : Subgroup G) (K' : Subgroup U)
  (hK : ∀ u : U, u ∈ K' ↔ (u : G) ∈ K)

include hK in
/-- The map `K' \ U → K \ G` induced by the inclusion, for `K' = K ∩ U`. -/
def subgroupQuotientMap : LeftQuotient K' → LeftQuotient K :=
  Quotient.map (fun u : U => (u : G)) fun a b hab => by
    have hab' : b * a⁻¹ ∈ K' := QuotientGroup.rightRel_apply.mp hab
    exact QuotientGroup.rightRel_apply.mpr ((hK (b * a⁻¹)).mp hab')

@[simp] theorem subgroupQuotientMap_mk (u : U) :
    subgroupQuotientMap U K K' hK (Quotient.mk _ u) = Quotient.mk _ (u : G) := rfl

theorem subgroupQuotientMap_injective :
    Function.Injective (subgroupQuotientMap U K K' hK) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  apply Quotient.sound
  have h : (b : G) * (a : G)⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
  exact QuotientGroup.rightRel_apply.mpr ((hK (b * a⁻¹)).mpr h)

theorem range_subgroupQuotientMap :
    range (subgroupQuotientMap U K K' hK) = leftQuotientMap K '' (U : Set G) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h a => exact ⟨a, a.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨Quotient.mk _ ⟨g, hg⟩, rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_subgroupQuotientMap : Continuous (subgroupQuotientMap U K K' hK) :=
  continuous_quot_lift _ ((leftQuotient_isOpenQuotientMap K).continuous.comp
    continuous_subtype_val)

theorem isOpenMap_subgroupQuotientMap (hU : IsOpen (U : Set G)) :
    IsOpenMap (subgroupQuotientMap U K K' hK) := by
  intro V hV
  have hpre : IsOpen ((leftQuotientMap K' : U → LeftQuotient K') ⁻¹' V) :=
    hV.preimage (leftQuotient_isOpenQuotientMap K').continuous
  have himage : subgroupQuotientMap U K K' hK '' V =
      leftQuotientMap K '' ((fun u : U => (u : G)) '' ((leftQuotientMap K' : U → _) ⁻¹' V)) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Quotient.inductionOn with
      | h a => exact ⟨a, ⟨a, hx, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨Quotient.mk _ a, ha, rfl⟩
  rw [himage]
  exact (leftQuotient_isOpenQuotientMap K).isOpenMap _ (hU.isOpenMap_subtype_val _ hpre)

theorem isOpenEmbedding_subgroupQuotientMap (hU : IsOpen (U : Set G)) :
    IsOpenEmbedding (subgroupQuotientMap U K K' hK) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_subgroupQuotientMap U K K' hK)
    (subgroupQuotientMap_injective U K K' hK) (isOpenMap_subgroupQuotientMap U K K' hK hU)

end SubgroupQuotient

section IndexTwo

variable {X V : Type*} [Group X] [MeasurableSpace X] [Group V] [MeasurableSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Group X] [Group V] in
/-- Integration over a group through a surjective measurable embedding. -/
theorem integral_comap_of_surjective (μ : Measure X) {e : V → X} (he : MeasurableEmbedding e)
    (hsurj : Function.Surjective e) (F : X → E) :
    ∫ v, F (e v) ∂(μ.comap e) = ∫ x, F x ∂μ := by
  rw [← he.integral_map, he.map_comap, hsurj.range_eq, Measure.restrict_univ]

omit [MeasurableSpace X] [MeasurableSpace V] in
/-- Membership in the image of a subgroup of index two, by a non-member `g`. -/
theorem mul_mem_range_iff_of_index_two (e : V →* X) {g : X} (hg : g ∉ e.range)
    (hidx : ∀ x, x ∉ e.range → x * g⁻¹ ∈ e.range) (x : X) :
    x * g ∈ e.range ↔ x ∉ e.range := by
  constructor
  · intro hx hx'
    apply hg
    simpa using e.range.mul_mem (e.range.inv_mem hx') hx
  · intro hx
    have hinv : g⁻¹ ∉ e.range := fun h => hg (by simpa using e.range.inv_mem h)
    have h2 : g⁻¹ * g⁻¹ ∈ e.range := hidx _ hinv
    have h3 : g * g ∈ e.range := by
      simpa [mul_assoc] using e.range.inv_mem h2
    simpa [mul_assoc] using e.range.mul_mem (hidx x hx) h3

/-- **Integration over a group with a subgroup of index two.** If `e : V → X` is a measurable
embedding onto a subgroup of index two and `g` lies outside it, the integral over `X` splits as
the integrals over `V` of `F ∘ e` and of `F (e · * g)` for the pulled-back measure. -/
theorem integral_eq_add_of_index_two [MeasurableMul X] (μ : Measure X) [IsMulRightInvariant μ]
    (e : V →* X) (he : MeasurableEmbedding e) {g : X} (hg : g ∉ e.range)
    (hidx : ∀ x, x ∉ e.range → x * g⁻¹ ∈ e.range) {F : X → E} (hF : Integrable F μ) :
    ∫ x, F x ∂μ = ∫ v, F (e v) ∂(μ.comap e) + ∫ v, F (e v * g) ∂(μ.comap e) := by
  have hS : MeasurableSet (range e) := he.measurableSet_range
  rw [← integral_add_compl hS hF]
  congr 1
  · rw [← he.map_comap, he.integral_map]
  · have h1 : ∫ v, F (e v * g) ∂(μ.comap e) = ∫ x in range e, F (x * g) ∂μ := by
      rw [← he.map_comap, he.integral_map]
    have hpre : (fun x => x * g) ⁻¹' (range e)ᶜ = range e := by
      ext x
      simp only [mem_preimage, mem_compl_iff]
      have := mul_mem_range_iff_of_index_two e hg hidx x
      simp only [MonoidHom.mem_range] at this
      simp only [mem_range]
      tauto
    rw [h1]
    have h2 := (measurePreserving_mul_right μ g).setIntegral_preimage_emb
      (measurableEmbedding_mulRight g) F (range e)ᶜ
    rw [hpre] at h2
    exact h2.symm

omit [MeasurableSpace X] [MeasurableSpace V] in
/-- Membership in the image of a subgroup of index two, by a non-member `g` acting on the
left. -/
theorem mul_mem_range_iff_of_index_two_left (e : V →* X) {g : X} (hg : g ∉ e.range)
    (hidx : ∀ x, x ∉ e.range → g⁻¹ * x ∈ e.range) (x : X) :
    g * x ∈ e.range ↔ x ∉ e.range := by
  constructor
  · intro hx hx'
    apply hg
    simpa using e.range.mul_mem hx (e.range.inv_mem hx')
  · intro hx
    have hinv : g⁻¹ ∉ e.range := fun h => hg (by simpa using e.range.inv_mem h)
    have h2 : g⁻¹ * g⁻¹ ∈ e.range := hidx _ hinv
    have h3 : g * g ∈ e.range := by
      simpa [mul_assoc] using e.range.inv_mem h2
    simpa [mul_assoc] using e.range.mul_mem h3 (hidx x hx)

/-- **Integration over a group with a subgroup of index two, left cosets.** If `e : V → X` is
a measurable embedding onto a subgroup of index two and `g` lies outside it, the integral over
`X` for a left invariant measure splits as the integrals over `V` of `F ∘ e` and of
`F (g * e ·)` for the pulled-back measure. -/
theorem integral_eq_add_of_index_two_left [MeasurableMul X] (μ : Measure X)
    [IsMulLeftInvariant μ] (e : V →* X) (he : MeasurableEmbedding e) {g : X} (hg : g ∉ e.range)
    (hidx : ∀ x, x ∉ e.range → g⁻¹ * x ∈ e.range) {F : X → E} (hF : Integrable F μ) :
    ∫ x, F x ∂μ = ∫ v, F (e v) ∂(μ.comap e) + ∫ v, F (g * e v) ∂(μ.comap e) := by
  have hS : MeasurableSet (range e) := he.measurableSet_range
  rw [← integral_add_compl hS hF]
  congr 1
  · rw [← he.map_comap, he.integral_map]
  · have h1 : ∫ v, F (g * e v) ∂(μ.comap e) = ∫ x in range e, F (g * x) ∂μ := by
      rw [← he.map_comap, he.integral_map]
    have hpre : (fun x => g * x) ⁻¹' (range e)ᶜ = range e := by
      ext x
      simp only [mem_preimage, mem_compl_iff]
      have := mul_mem_range_iff_of_index_two_left e hg hidx x
      simp only [MonoidHom.mem_range] at this
      simp only [mem_range]
      tauto
    rw [h1]
    have h2 := (measurePreserving_mul_left μ g).setIntegral_preimage_emb
      (measurableEmbedding_mulLeft g) F (range e)ᶜ
    rw [hpre] at h2
    exact h2.symm

end IndexTwo

section Orbital

set_option quotPrecheck false

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (U : Subgroup G) (δ : U)

local notation "HG" => twistedCentralizer (MonoidHom.id G) (δ : G)
local notation "HU" => twistedCentralizer (MonoidHom.id U) δ

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem isClosed_centralizer_id (γ : G) :
    IsClosed (twistedCentralizer (MonoidHom.id G) γ : Set G) :=
  isClosed_eq ((continuous_inv.mul continuous_const).mul
    (continuous_id : Continuous (MonoidHom.id G))) continuous_const

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem mem_centralizer_subgroup_iff (v : U) : v ∈ HU ↔ (v : G) ∈ HG := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer, Subtype.ext_iff]
  simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The inclusion of the centralizer of `δ` in `U` into its centralizer in `G`. -/
def centralizerInclusion : HU →* HG where
  toFun h := ⟨((h : U) : G), (mem_centralizer_subgroup_iff U δ h).mp h.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem isOpenEmbedding_centralizerInclusion (hU : IsOpen (U : Set G)) :
    IsOpenEmbedding (centralizerInclusion U δ) := by
  have hcont : Continuous (centralizerInclusion U δ) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
  · intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun h : HG => (h : G)) hab))
  · have hemb : IsEmbedding (fun h : HG => (h : G)) := IsEmbedding.subtypeVal
    intro S hS
    obtain ⟨T, hT, rfl⟩ := hS
    obtain ⟨W, hW, hWT⟩ := hT
    refine ⟨W ∩ U, hW.inter hU, ?_⟩
    ext h
    simp only [mem_preimage, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨hW', hU'⟩
      refine ⟨⟨⟨h, hU'⟩, (mem_centralizer_subgroup_iff U δ ⟨h, hU'⟩).mpr h.property⟩, ?_, rfl⟩
      rw [← hWT]
      exact hW'
    · rintro ⟨x, hx, rfl⟩
      rw [← hWT] at hx
      exact ⟨hx, (x : U).property⟩

variable [MeasurableSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
  [BorelSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id U) δ)]
  [BorelSpace (twistedCentralizer (MonoidHom.id U) δ)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem measurableEmbedding_centralizerInclusion (hU : IsOpen (U : Set G)) :
    MeasurableEmbedding (centralizerInclusion U δ) :=
  (isOpenEmbedding_centralizerInclusion U δ hU).measurableEmbedding

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
  [BorelSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id U) δ)]
  [BorelSpace (twistedCentralizer (MonoidHom.id U) δ)] in
theorem mem_range_centralizerInclusion (h : HG) :
    h ∈ (centralizerInclusion U δ).range ↔ (h : G) ∈ U := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (x : U).property
  · intro hU
    exact ⟨⟨⟨h, hU⟩, (mem_centralizer_subgroup_iff U δ ⟨h, hU⟩).mpr h.property⟩, rfl⟩

/-- The restriction of a compactly supported continuous function along a closed embedding. -/
def ccComp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F : C_c(Y, ℝ)) {e : X → Y}
    (he : IsClosedEmbedding e) : C_c(X, ℝ) where
  toFun x := F (e x)
  continuous_toFun := F.continuous.comp he.continuous
  hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding he

@[simp] theorem ccComp_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C_c(Y, ℝ)) {e : X → Y} (he : IsClosedEmbedding e) (x : X) :
    ccComp F he x = F (e x) := rfl

variable {μ : Measure G} [IsMulRightInvariant μ]
variable {μHG : Measure (twistedCentralizer (MonoidHom.id G) (δ : G))} [IsHaarMeasure μHG]
  [IsMulRightInvariant μHG]
variable {μHU : Measure (twistedCentralizer (MonoidHom.id U) δ)} [IsMulRightInvariant μHU]
variable [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μHG] [IsMulRightInvariant μ]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))] in
/-- When the centralizer of `δ` lies in `U`, the fibre averages over the two centralizers agree
at the points of `U`. -/
theorem quotientAverageReal_mk_of_le (hU : IsOpen (U : Set G)) (hsub : ∀ h : HG, (h : G) ∈ U)
    (hμHU : μHU = μHG.comap (centralizerInclusion U δ)) (f : G → ℝ) (v : U) :
    quotientAverageReal HG μHG f (Quotient.mk _ (v : G)) =
      quotientAverageReal HU μHU (fun w : U => f w) (Quotient.mk _ v) := by
  rw [quotientAverageReal_mk, quotientAverageReal_mk, hμHU]
  have hsurj : Function.Surjective (centralizerInclusion U δ) := fun h =>
    (mem_range_centralizerInclusion U δ h).mpr (hsub h)
  exact (integral_comap_of_surjective μHG (measurableEmbedding_centralizerInclusion U δ hU)
    hsurj (fun h : HG => f (h.val * v))).symm

omit [IsMulRightInvariant μ] in
/-- **Index one.** If `U = G`, the orbital integral over `G` is the one over `U`. -/
theorem orbitalIntegral_eq_of_forall_mem
    (hU : IsOpen (U : Set G)) (hall : ∀ x : G, x ∈ U)
    (hμHU : μHU = μHG.comap (centralizerInclusion U δ))
    {ν : Measure (LeftQuotient HG)} (hν : IsCompatible HG μ μHG ν)
    {νU : Measure (LeftQuotient HU)} (hνU : IsCompatible HU (μ.comap Subtype.val) μHU νU)
    (f : G → ℂ) :
    orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v) := by
  have hHG : IsClosed (HG : Set G) := isClosed_centralizer_id (δ : G)
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hU
  have := leftQuotient_t2Space HG hHG
  have := leftQuotient_locallyCompactSpace (G := G) HG
  have := leftQuotient_secondCountableTopology HG
  have : νU.Regular := hνU.regular
  have hsub : ∀ h : HG, (h : G) ∈ U := fun h => hall h
  set j := subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) with hj_def
  have hjo := isOpenEmbedding_subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) hU
  have hjsurj : Function.Surjective j := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ ⟨x, hall x⟩, rfl⟩
  have hjc : IsClosedEmbedding j := ⟨hjo.isEmbedding, by rw [hjsurj.range_eq]; exact isClosed_univ⟩
  have := isFiniteMeasureOnCompacts_map_of_isClosedEmbedding hjc νU
  have : (νU.map j).Regular := regular_of_isFiniteMeasureOnCompacts _
  have hcpt : IsClosedEmbedding (Subtype.val : U → G) := hUc.isClosedEmbedding_subtypeVal
  have hweil : ∀ F : C_c(G, ℝ),
      ∫ q, quotientAverageReal HG μHG F q ∂(νU.map j) = ∫ x, F x ∂μ := by
    intro F
    rw [hjc.measurableEmbedding.integral_map]
    have e1 : ∀ q, quotientAverageReal HG μHG F (j q) =
        quotientAverageReal HU μHU (ccComp F hcpt) q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v => exact quotientAverageReal_mk_of_le U δ hU hsub hμHU F v
    simp_rw [e1]
    rw [hνU.integral_quotientAverageReal (⇑(ccComp F hcpt)) (ccComp F hcpt).continuous
      (ccComp F hcpt).hasCompactSupport]
    exact integral_comap_of_surjective μ (MeasurableEmbedding.subtype_coe hU.measurableSet)
      (fun x => ⟨⟨x, hall x⟩, rfl⟩) F
  have hν' := IsCompatible.eq_of_integral_quotientAverageReal hHG hν hweil
  change ∫ q, twistedOrbitFunction (MonoidHom.id G) (δ : G) f q ∂ν =
    ∫ q, twistedOrbitFunction (MonoidHom.id U) δ (fun v : U => f v) q ∂νU
  rw [← hν', hjc.measurableEmbedding.integral_map]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h v => rfl

/-- **Index two, centralizer inside `U`.** If `G = U ⊔ U g` and the centralizer of `δ` lies in
`U`, the orbital integral over `G` is the sum of the orbital integrals over `U` of `f` and of
`v ↦ f (g⁻¹ v g)`. -/
theorem orbitalIntegral_eq_add_of_centralizer_le [IsFiniteMeasureOnCompacts μ]
    (hU : IsOpen (U : Set G)) (hsub : ∀ h : HG, (h : G) ∈ U) {g : G} (hg : g ∉ U)
    (hidx : ∀ x : G, x ∉ U → x * g⁻¹ ∈ U)
    (hμHU : μHU = μHG.comap (centralizerInclusion U δ))
    {ν : Measure (LeftQuotient HG)} (hν : IsCompatible HG μ μHG ν)
    {νU : Measure (LeftQuotient HU)} (hνU : IsCompatible HU (μ.comap Subtype.val) μHU νU)
    (f : G → ℂ) (hf : Integrable (twistedOrbitFunction (MonoidHom.id G) (δ : G) f) ν) :
    orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v) +
      orbitalIntegral δ νU (fun v : U => f (g⁻¹ * v * g)) := by
  have hHG : IsClosed (HG : Set G) := isClosed_centralizer_id (δ : G)
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hU
  have := leftQuotient_t2Space HG hHG
  have := leftQuotient_locallyCompactSpace (G := G) HG
  have := leftQuotient_secondCountableTopology HG
  have : νU.Regular := hνU.regular
  set j := subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) with hj_def
  have hjo := isOpenEmbedding_subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) hU
  have hrange : range j = leftQuotientMap HG '' (U : Set G) := range_subgroupQuotientMap _ _ _ _
  have hsat : leftQuotientMap HG ⁻¹' (leftQuotientMap HG '' (U : Set G)) = U := by
    ext x
    constructor
    · rintro ⟨v, hv, hvx⟩
      have hx : x * v⁻¹ ∈ HG := QuotientGroup.rightRel_apply.mp (Quotient.exact hvx)
      have := U.mul_mem (hsub ⟨_, hx⟩) hv
      simpa using this
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hjc : IsClosedEmbedding j := ⟨hjo.isEmbedding, by
    rw [hrange, ← (leftQuotient_isOpenQuotientMap HG).isQuotientMap.isClosed_preimage, hsat]
    exact hUc⟩
  set k := rightTranslate HG g ∘ j with hk_def
  have hkc : IsClosedEmbedding k := (rightTranslate HG g).isClosedEmbedding.comp hjc
  have := isFiniteMeasureOnCompacts_map_of_isClosedEmbedding hjc νU
  have := isFiniteMeasureOnCompacts_map_of_isClosedEmbedding hkc νU
  have := isFiniteMeasureOnCompacts_add (νU.map j) (νU.map k)
  have : (νU.map j + νU.map k).Regular := regular_of_isFiniteMeasureOnCompacts _
  have hcpt : IsClosedEmbedding (Subtype.val : U → G) := hUc.isClosedEmbedding_subtypeVal
  have hcptg : IsClosedEmbedding (fun v : U => (v : G) * g) :=
    (Homeomorph.mulRight g).isClosedEmbedding.comp hcpt
  have hweil : ∀ F : C_c(G, ℝ),
      ∫ q, quotientAverageReal HG μHG F q ∂(νU.map j + νU.map k) = ∫ x, F x ∂μ := by
    intro F
    have hint : ∀ ρ : Measure (LeftQuotient HG), IsFiniteMeasureOnCompacts ρ →
        Integrable (quotientAverageReal HG μHG F) ρ := fun ρ _ =>
      (quotientAverageRealPositive HG hHG μHG F).continuous.integrable_of_hasCompactSupport
        (quotientAverageRealPositive HG hHG μHG F).hasCompactSupport
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      hjc.measurableEmbedding.integral_map, hkc.measurableEmbedding.integral_map]
    have e1 : ∀ q, quotientAverageReal HG μHG F (j q) =
        quotientAverageReal HU μHU (ccComp F hcpt) q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v => exact quotientAverageReal_mk_of_le U δ hU hsub hμHU F v
    have e2 : ∀ q, quotientAverageReal HG μHG F (k q) =
        quotientAverageReal HU μHU (ccComp F hcptg) q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v =>
        have := quotientAverageReal_mk_of_le U δ hU hsub hμHU (fun x => F (x * g)) v
        simp only [quotientAverageReal_mk] at this ⊢
        simpa [k, j, mul_assoc] using this
    simp_rw [e1, e2]
    rw [hνU.integral_quotientAverageReal (⇑(ccComp F hcpt)) (ccComp F hcpt).continuous
        (ccComp F hcpt).hasCompactSupport,
      hνU.integral_quotientAverageReal (⇑(ccComp F hcptg)) (ccComp F hcptg).continuous
        (ccComp F hcptg).hasCompactSupport]
    have hg' : g ∉ U.subtype.range := by rwa [Subgroup.range_subtype]
    have hidx' : ∀ x, x ∉ U.subtype.range → x * g⁻¹ ∈ U.subtype.range := by
      rw [Subgroup.range_subtype]
      exact hidx
    exact (integral_eq_add_of_index_two μ U.subtype
      (MeasurableEmbedding.subtype_coe hU.measurableSet) hg' hidx'
      (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)).symm
  have hν' := IsCompatible.eq_of_integral_quotientAverageReal hHG hν hweil
  rw [← hν'] at hf
  change ∫ q, twistedOrbitFunction (MonoidHom.id G) (δ : G) f q ∂ν =
    ∫ q, twistedOrbitFunction (MonoidHom.id U) δ (fun v : U => f v) q ∂νU +
      ∫ q, twistedOrbitFunction (MonoidHom.id U) δ (fun v : U => f (g⁻¹ * v * g)) q ∂νU
  rw [← hν', integral_add_measure (hf.mono_measure (Measure.le_add_right le_rfl))
      (hf.mono_measure (Measure.le_add_left le_rfl)),
    hjc.measurableEmbedding.integral_map, hkc.measurableEmbedding.integral_map]
  congr 1
  · congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h v => rfl
  · congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h v =>
      change f (((v : G) * g)⁻¹ * (δ : G) * ((v : G) * g)) =
        f (g⁻¹ * ((v : G)⁻¹ * (δ : G) * (v : G)) * g)
      simp only [mul_inv_rev, mul_assoc]

omit [IsMulRightInvariant μ] in
/-- **Index two, centralizer meeting both cosets.** If `G = U ⊔ h₁ U` for an element `h₁` of
the centralizer of `δ` outside `U`, the orbital integral over `G` is the one over `U`. -/
theorem orbitalIntegral_eq_of_centralizer_not_le [IsMulLeftInvariant μ]
    [IsFiniteMeasureOnCompacts μ] (hU : IsOpen (U : Set G)) {h₁ : G} (hh₁ : h₁ ∈ HG)
    (hh₁U : h₁ ∉ U) (hidx : ∀ x : G, x ∉ U → h₁⁻¹ * x ∈ U)
    (hμHU : μHU = μHG.comap (centralizerInclusion U δ))
    {ν : Measure (LeftQuotient HG)} (hν : IsCompatible HG μ μHG ν)
    {νU : Measure (LeftQuotient HU)} (hνU : IsCompatible HU (μ.comap Subtype.val) μHU νU)
    (f : G → ℂ) :
    orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v) := by
  have hHG : IsClosed (HG : Set G) := isClosed_centralizer_id (δ : G)
  have hHU : IsClosed (HU : Set U) := isClosed_centralizer_id δ
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hU
  have : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have := leftQuotient_t2Space HG hHG
  have := leftQuotient_locallyCompactSpace (G := G) HG
  have := leftQuotient_secondCountableTopology HG
  have : νU.Regular := hνU.regular
  set j := subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) with hj_def
  have hjo := isOpenEmbedding_subgroupQuotientMap U HG HU (mem_centralizer_subgroup_iff U δ) hU
  have hjsurj : Function.Surjective j := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : x ∈ U
      · exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
      · refine ⟨Quotient.mk _ ⟨h₁⁻¹ * x, hidx x hx⟩, ?_⟩
        change Quotient.mk _ (h₁⁻¹ * x) = Quotient.mk _ x
        exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using hh₁))
  have hjc : IsClosedEmbedding j := ⟨hjo.isEmbedding, by rw [hjsurj.range_eq]; exact isClosed_univ⟩
  have := isFiniteMeasureOnCompacts_map_of_isClosedEmbedding hjc νU
  have : (νU.map j).Regular := regular_of_isFiniteMeasureOnCompacts _
  have hcpt : IsClosedEmbedding (Subtype.val : U → G) := hUc.isClosedEmbedding_subtypeVal
  have hcpth : IsClosedEmbedding (fun v : U => h₁ * (v : G)) :=
    (Homeomorph.mulLeft h₁).isClosedEmbedding.comp hcpt
  have hg' : (⟨h₁, hh₁⟩ : HG) ∉ (centralizerInclusion U δ).range := by
    rwa [mem_range_centralizerInclusion]
  have hidx' : ∀ x : HG, x ∉ (centralizerInclusion U δ).range →
      (⟨h₁, hh₁⟩ : HG)⁻¹ * x ∈ (centralizerInclusion U δ).range := by
    intro x hx
    rw [mem_range_centralizerInclusion] at hx ⊢
    exact hidx x hx
  have hweil : ∀ F : C_c(G, ℝ),
      ∫ q, quotientAverageReal HG μHG F q ∂(νU.map j) = ∫ x, F x ∂μ := by
    intro F
    rw [hjc.measurableEmbedding.integral_map]
    have e1 : ∀ q, quotientAverageReal HG μHG F (j q) =
        quotientAverageReal HU μHU (ccComp F hcpt) q +
          quotientAverageReal HU μHU (ccComp F hcpth) q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v =>
        change quotientAverageReal HG μHG F (Quotient.mk _ (v : G)) = _
        rw [quotientAverageReal_mk, quotientAverageReal_mk, quotientAverageReal_mk, hμHU]
        have hemb : IsClosedEmbedding (fun h : HG => (h : G) * v) :=
          (Homeomorph.mulRight (v : G)).isClosedEmbedding.comp hHG.isClosedEmbedding_subtypeVal
        refine (integral_eq_add_of_index_two_left μHG (centralizerInclusion U δ)
          (measurableEmbedding_centralizerInclusion U δ hU) hg' hidx'
          ((ccComp F hemb).continuous.integrable_of_hasCompactSupport
            (ccComp F hemb).hasCompactSupport)).trans ?_
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        change F (h₁ * ((w : U) : G) * v) = F (h₁ * (((w : U) : G) * v))
        rw [mul_assoc]
    have : IsHaarMeasure μHU := hμHU ▸
      IsHaarMeasure.comap (mH := ContinuousMul.measurableMul) μHG
        (isOpenEmbedding_centralizerInclusion U δ hU)
    have hint : ∀ F' : C_c(U, ℝ), Integrable (quotientAverageReal HU μHU F') νU := fun F' =>
      (quotientAverageRealPositive HU hHU μHU F').continuous.integrable_of_hasCompactSupport
        (quotientAverageRealPositive HU hHU μHU F').hasCompactSupport
    simp_rw [e1]
    rw [integral_add (hint _) (hint _),
      hνU.integral_quotientAverageReal (⇑(ccComp F hcpt)) (ccComp F hcpt).continuous
        (ccComp F hcpt).hasCompactSupport,
      hνU.integral_quotientAverageReal (⇑(ccComp F hcpth)) (ccComp F hcpth).continuous
        (ccComp F hcpth).hasCompactSupport]
    have hgU : h₁ ∉ U.subtype.range := by rwa [Subgroup.range_subtype]
    have hidxU : ∀ x, x ∉ U.subtype.range → h₁⁻¹ * x ∈ U.subtype.range := by
      rw [Subgroup.range_subtype]
      exact hidx
    exact (integral_eq_add_of_index_two_left μ U.subtype
      (MeasurableEmbedding.subtype_coe hU.measurableSet) hgU hidxU
      (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)).symm
  have hν' := IsCompatible.eq_of_integral_quotientAverageReal hHG hν hweil
  change ∫ q, twistedOrbitFunction (MonoidHom.id G) (δ : G) f q ∂ν =
    ∫ q, twistedOrbitFunction (MonoidHom.id U) δ (fun v : U => f v) q ∂νU
  rw [← hν', hjc.measurableEmbedding.integral_map]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h v => rfl

end Orbital

section Statement

/-- **Orbital integrals on an open subgroup of index at most two.** Let `U` be an open subgroup
of a locally compact second countable Hausdorff group `G` with a bi-invariant Haar measure `μ`,
let `δ ∈ U`, let `μ_{G_δ}` be a bi-invariant Haar measure on the centralizer `G_δ` of `δ` in `G`
with restriction `μ_{U_δ}` to the centralizer `U_δ` of `δ` in `U`, and let `ν`, `νU` be
compatible quotient measures on `G_δ \ G` and `U_δ \ U`. Then for every `f : G → ℂ`:

* if `U = G`, the orbital integrals of `f` over `G` and over `U` agree;
* if `G_δ` contains an element `h₁ ∉ U` with `G = U ⊔ h₁ U`, they agree;
* if `G_δ ⊆ U`, `g ∉ U` and `G = U ⊔ U g`, and the orbit function of `f` is `ν`-integrable,
  the orbital integral over `G` is the sum of the orbital integrals over `U` of `f` and of
  `u ↦ f (g⁻¹ u g)`. -/
def OpenSubgroupOrbitalIntegralStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (U : Subgroup G) (δ : U)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
    [BorelSpace (twistedCentralizer (MonoidHom.id G) (δ : G))]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id U) δ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id U) δ)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G)))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))]
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (μHG : Measure (twistedCentralizer (MonoidHom.id G) (δ : G))) [IsHaarMeasure μHG]
    [IsMulRightInvariant μHG]
    (μHU : Measure (twistedCentralizer (MonoidHom.id U) δ)) [IsMulRightInvariant μHU]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (δ : G))))
    (νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ))),
    IsOpen (U : Set G) → μHU = μHG.comap (centralizerInclusion U δ) →
    IsCompatible _ μ μHG ν → IsCompatible _ (μ.comap Subtype.val) μHU νU →
    ∀ f : G → ℂ,
      ((∀ x : G, x ∈ U) →
        orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v)) ∧
      (∀ h₁ ∈ (twistedCentralizer (MonoidHom.id G) (δ : G)), h₁ ∉ U →
        (∀ x : G, x ∉ U → h₁⁻¹ * x ∈ U) →
        orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v)) ∧
      ((∀ h ∈ (twistedCentralizer (MonoidHom.id G) (δ : G)), h ∈ U) → ∀ g : G, g ∉ U →
        (∀ x : G, x ∉ U → x * g⁻¹ ∈ U) →
        Integrable (twistedOrbitFunction (MonoidHom.id G) (δ : G) f) ν →
        orbitalIntegral (δ : G) ν f = orbitalIntegral δ νU (fun v : U => f v) +
          orbitalIntegral δ νU (fun v : U => f (g⁻¹ * v * g)))

/-- Proof of `OpenSubgroupOrbitalIntegralStatement`. -/
theorem openSubgroupOrbitalIntegral : OpenSubgroupOrbitalIntegralStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ U δ _ _ _ _ _ _ _ _ μ _ _ μHG _ _ μHU _ ν νU hU hμHU hν hνU f
  exact ⟨fun hall => orbitalIntegral_eq_of_forall_mem U δ hU hall hμHU hν hνU f,
    fun _ hh₁ hh₁U hidx =>
      orbitalIntegral_eq_of_centralizer_not_le U δ hU hh₁ hh₁U hidx hμHU hν hνU f,
    fun hsub _ hg hidx hf => orbitalIntegral_eq_add_of_centralizer_le U δ hU
      (fun h => hsub h h.property) hg hidx hμHU hν hνU f hf⟩

end Statement

end Langlands.TraceFormula
