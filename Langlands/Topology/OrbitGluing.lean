import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Bases

/-!
# Gluing a topology and a measure along orbit charts

The definitions `Transitions` and `IsGlued` allow arbitrary measurable structures.
For the measure results we use the Borel σ-algebras of the chart domains `Y x` and
of `X` with the topology under consideration.

Suppose the charts `E x : Y x → X` are injective, admit a countable subcover and
satisfy `Transitions`. Charts whose images meet then differ by a measure-preserving
homeomorphism, so their images coincide. In the final topology each chart is an
open embedding. There is a unique Borel measure inducing the given chart measures
(`exists_isGlued`, `IsGlued.measure_eq`). The comparison of measures uses the
transitions and the countable subcover to sum over distinct images.

For Hausdorff, locally compact, second countable charts with measures finite on
compact sets, the glued space has these properties and the glued measure is regular.
A map of `X` acting by a measure-preserving homeomorphism in each chart is continuous
and preserves the glued measure.
-/

noncomputable section

open MeasureTheory Topology Set Function

namespace Langlands.OrbitGluing

universe uX uι uY

variable {X : Type uX} {ι : Type uι} {Y : ι → Type uY}
  [∀ x, TopologicalSpace (Y x)] [∀ x, MeasurableSpace (Y x)]

/-- Two charts that meet in one point differ by a measure preserving homeomorphism of
their domains. -/
def Transitions (E : ∀ x, Y x → X) (ν : ∀ x, Measure (Y x)) : Prop :=
  ∀ (x y : ι) (a : Y x) (b : Y y), E x a = E y b →
    ∃ L : Y y ≃ₜ Y x, (∀ b, E y b = E x (L b)) ∧ MeasurePreserving L (ν y) (ν x)

/-- The charts are open embeddings and carry the given measures. -/
def IsGlued [TopologicalSpace X] [MeasurableSpace X] (E : ∀ x, Y x → X)
    (ν : ∀ x, Measure (Y x)) (μ : Measure X) : Prop :=
  (∀ x, IsOpenEmbedding (E x)) ∧ ∀ x s, MeasurableSet s → ν x s = μ (E x '' s)

variable {E : ∀ x, Y x → X} {ν : ∀ x, Measure (Y x)}

theorem Transitions.range_eq (hT : Transitions E ν) {x y : ι} {a : Y x} {b : Y y}
    (h : E x a = E y b) : range (E x) = range (E y) := by
  obtain ⟨L, hL, -⟩ := hT x y a b h
  ext c
  constructor
  · rintro ⟨a', rfl⟩
    exact ⟨L.symm a', by rw [hL, Homeomorph.apply_symm_apply]⟩
  · rintro ⟨b', rfl⟩
    exact ⟨L b', (hL b').symm⟩

theorem Transitions.range_eq_or_disjoint (hT : Transitions E ν) (x y : ι) :
    range (E x) = range (E y) ∨ Disjoint (range (E x)) (range (E y)) := by
  by_cases h : ∃ a b, E x a = E y b
  · obtain ⟨a, b, h⟩ := h
    exact Or.inl (hT.range_eq h)
  · refine Or.inr (Set.disjoint_left.2 ?_)
    rintro c ⟨a, rfl⟩ ⟨b, hb⟩
    exact h ⟨a, b, hb.symm⟩

/-- The final topology of the charts. -/
@[instance_reducible]
def gluedTopology (E : ∀ x, Y x → X) : TopologicalSpace X :=
  ⨆ x, TopologicalSpace.coinduced (E x) inferInstance

theorem isOpenEmbedding_gluedTopology (hE : ∀ x, Injective (E x)) (hT : Transitions E ν)
    (x : ι) : @IsOpenEmbedding _ _ _ (gluedTopology E) (E x) := by
  let _ := gluedTopology E
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (hE x) ?_
  · exact continuous_iff_coinduced_le.2
      (le_iSup (fun x => TopologicalSpace.coinduced (E x) inferInstance) x)
  · intro U hU
    change IsOpen[⨆ y, TopologicalSpace.coinduced (E y) inferInstance] _
    rw [isOpen_iSup_iff]
    intro y
    rw [isOpen_coinduced]
    by_cases h : ∃ a b, E x a = E y b
    · obtain ⟨a, b, hab⟩ := h
      obtain ⟨L, hL, -⟩ := hT x y a b hab
      have hpre : E y ⁻¹' (E x '' U) = L ⁻¹' U := by
        ext b'
        simp only [mem_preimage, mem_image, hL]
        constructor
        · rintro ⟨a', ha', he⟩
          rwa [← hE x he]
        · intro hb'
          exact ⟨L b', hb', rfl⟩
      rw [hpre]
      exact hU.preimage L.continuous
    · have hpre : E y ⁻¹' (E x '' U) = ∅ := by
        ext b'
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro a' _ he
        exact h ⟨a', b', he⟩
      rw [hpre]
      exact isOpen_empty

/-- **Existence of the glued topology and measure.** The measure is the sum, over the
countably many distinct images, of the pushforward of the measure of one chart. -/
theorem exists_isGlued [∀ x, BorelSpace (Y x)] (hE : ∀ x, Injective (E x)) (hT : Transitions E ν) {S : Set ι}
    (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) :
    ∃ (τ : TopologicalSpace X) (μ : @Measure X (@borel X τ)),
      @IsGlued X ι Y _ _ τ (@borel X τ) E ν μ := by
  let _ : TopologicalSpace X := gluedTopology E
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hemb : ∀ x, IsOpenEmbedding (E x) := isOpenEmbedding_gluedTopology hE hT
  let O := (fun x => range (E x)) '' S
  have : Countable O := (hS.image _).to_subtype
  have hrep : ∀ o : O, ∃ x, x ∈ S ∧ range (E x) = o.1 := fun o => o.2
  choose r _ hr using hrep
  refine ⟨_, Measure.sum fun o : O => (ν (r o)).map (E (r o)), hemb, ?_⟩
  intro x s hs
  have hmeas : MeasurableSet (E x '' s) := (hemb x).measurableEmbedding.measurableSet_image.2 hs
  rw [Measure.sum_apply _ hmeas]
  rcases isEmpty_or_nonempty (Y x) with hY | ⟨⟨a₀⟩⟩
  · have hs0 : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs0
    simp
  obtain ⟨y, hyS, b, hb⟩ := hcov (E x a₀)
  let o₀ : O := ⟨range (E y), mem_image_of_mem _ hyS⟩
  have hro₀ : range (E (r o₀)) = range (E x) := by
    rw [hr o₀, show (o₀ : Set X) = range (E y) from rfl]
    exact hT.range_eq hb
  obtain ⟨a', ha'⟩ : E x a₀ ∈ range (E (r o₀)) := hro₀ ▸ mem_range_self a₀
  obtain ⟨L, hL, hLm⟩ := hT (r o₀) x a' a₀ ha'
  rw [tsum_eq_single o₀]
  · rw [Measure.map_apply (hemb _).continuous.measurable hmeas]
    have hpre : E (r o₀) ⁻¹' (E x '' s) = L.symm ⁻¹' s := by
      ext z
      simp only [mem_preimage, mem_image, hL]
      constructor
      · rintro ⟨a, ha, he⟩
        rw [← (hE _ he), Homeomorph.symm_apply_apply]
        exact ha
      · intro hz
        exact ⟨L.symm z, hz, by rw [Homeomorph.apply_symm_apply]⟩
    rw [hpre, ← hLm.measure_preimage (L.symm.continuous.measurable hs).nullMeasurableSet]
    congr 1
    ext a
    simp
  · intro o ho
    rw [Measure.map_apply (hemb _).continuous.measurable hmeas]
    have hpre : E (r o) ⁻¹' (E x '' s) = ∅ := by
      ext z
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a _ he
      apply ho
      apply Subtype.ext
      rw [← hr o, ← hr o₀, hro₀]
      exact (hT.range_eq he).symm
    rw [hpre, measure_empty]

omit [∀ x, MeasurableSpace (Y x)] in
/-- For a topology in which the charts are open embeddings covering `X`, a set is open
exactly when all its preimages in the charts are open. -/
theorem isOpen_iff_forall_isOpen_preimage [TopologicalSpace X] (hE : ∀ x, IsOpenEmbedding (E x))
    (hcov : ∀ c, ∃ x, ∃ a, E x a = c) {U : Set X} : IsOpen U ↔ ∀ x, IsOpen (E x ⁻¹' U) := by
  refine ⟨fun hU x => hU.preimage (hE x).continuous, fun h => ?_⟩
  have hU : U = ⋃ x, E x '' (E x ⁻¹' U) := by
    ext c
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · intro hc
      obtain ⟨x, a, rfl⟩ := hcov c
      exact ⟨x, a, hc, rfl⟩
    · rintro ⟨x, a, ha, rfl⟩
      exact ha
  rw [hU]
  exact isOpen_iUnion fun x => (hE x).isOpenMap _ (h x)

omit [∀ x, MeasurableSpace (Y x)] in
/-- There is at most one topology in which the charts are open embeddings covering `X`. -/
theorem topology_eq_of_isOpenEmbedding {τ τ' : TopologicalSpace X}
    (h : ∀ x, @IsOpenEmbedding (Y x) X _ τ (E x)) (h' : ∀ x, @IsOpenEmbedding (Y x) X _ τ' (E x))
    (hcov : ∀ c, ∃ x, ∃ a, E x a = c) : τ = τ' := by
  have key : ∀ σ : TopologicalSpace X, (∀ x, @IsOpenEmbedding (Y x) X _ σ (E x)) →
      ∀ U, IsOpen[σ] U ↔ ∀ x, IsOpen (E x ⁻¹' U) := by
    intro σ hσ U
    exact isOpen_iff_forall_isOpen_preimage hσ hcov
  ext U
  rw [key τ h U, key τ' h' U]

section Glued

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {S : Set ι}

theorem IsGlued.isClosed_range (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) (x : ι) : IsClosed (range (E x)) := by
  rw [← isOpen_compl_iff]
  have hc : (range (E x))ᶜ =
      ⋃ (y : ι) (_ : Disjoint (range (E x)) (range (E y))), range (E y) := by
    ext c
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    constructor
    · intro hc
      obtain ⟨y, -, b, rfl⟩ := hcov c
      refine ⟨y, ?_, b, rfl⟩
      rcases hT.range_eq_or_disjoint x y with h | h
      · exact absurd (h ▸ mem_range_self b) hc
      · exact h
    · rintro ⟨y, hd, hcy⟩ hcx
      exact Set.disjoint_left.1 hd hcx hcy
  rw [hc]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => (hg.1 y).isOpen_range

theorem IsGlued.t2Space [∀ x, T2Space (Y x)] (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) : T2Space X := by
  refine ⟨fun c c' hne => ?_⟩
  obtain ⟨x, -, a, rfl⟩ := hcov c
  by_cases hc' : c' ∈ range (E x)
  · obtain ⟨a', rfl⟩ := hc'
    have hne' : a ≠ a' := fun h => hne (h ▸ rfl)
    obtain ⟨U, V, hU, hV, haU, ha'V, hUV⟩ := t2_separation hne'
    exact ⟨E x '' U, E x '' V, (hg.1 x).isOpenMap U hU, (hg.1 x).isOpenMap V hV,
      mem_image_of_mem _ haU, mem_image_of_mem _ ha'V,
      (Set.disjoint_image_iff (hg.1 x).injective).2 hUV⟩
  · exact ⟨range (E x), (range (E x))ᶜ, (hg.1 x).isOpen_range,
      (hg.isClosed_range hT hcov x).isOpen_compl, mem_range_self a, hc', disjoint_compl_right⟩

theorem IsGlued.locallyCompactSpace [∀ x, LocallyCompactSpace (Y x)] (hg : IsGlued E ν μ)
    (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) : LocallyCompactSpace X := by
  refine ⟨fun c n hn => ?_⟩
  obtain ⟨x, -, a, rfl⟩ := hcov c
  rw [← (hg.1 x).map_nhds_eq a] at hn
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (Filter.mem_map.1 hn)
  refine ⟨E x '' K, ?_, image_subset_iff.2 hKn, hKc.image (hg.1 x).continuous⟩
  rw [← (hg.1 x).map_nhds_eq a]
  exact Filter.image_mem_map hK

theorem IsGlued.secondCountableTopology [∀ x, SecondCountableTopology (Y x)]
    (hg : IsGlued E ν μ) (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) :
    SecondCountableTopology X := by
  have : Countable S := hS.to_subtype
  have : ∀ x : S, SecondCountableTopology (range (E x)) := fun x =>
    (hg.1 x).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun x : S => range (E x)) (fun x => (hg.1 x).isOpen_range) ?_
  refine eq_univ_of_forall fun c => ?_
  obtain ⟨x, hx, a, rfl⟩ := hcov c
  exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_range_self a⟩

variable [BorelSpace X] [∀ x, BorelSpace (Y x)]

theorem IsGlued.measure_image_preimage (hg : IsGlued E ν μ) (x : ι) {B : Set X}
    (hB : MeasurableSet B) : μ (B ∩ range (E x)) = ν x (E x ⁻¹' B) := by
  rw [hg.2 x _ ((hg.1 x).continuous.measurable hB), image_preimage_eq_inter_range]

/-- The measure of a Borel set is determined by the measures of its preimages in the
charts, also when two glued measures are compared. -/
theorem IsGlued.measure_eq_measure_of_preimage {ν' : ∀ x, Measure (Y x)} {μ' : Measure X}
    (hT : Transitions E ν) (hg : IsGlued E ν μ) (hg' : IsGlued E ν' μ')
    (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) {B B' : Set X}
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : ∀ x, ν x (E x ⁻¹' B) = ν' x (E x ⁻¹' B')) : μ B = μ' B' := by
  let O := (fun x => range (E x)) '' S
  have : Countable O := (hS.image _).to_subtype
  have hrep : ∀ o : O, ∃ x, x ∈ S ∧ range (E x) = o.1 := fun o => o.2
  choose r _ hr using hrep
  have hdisj : Pairwise fun o o' : O => Disjoint (o : Set X) o' := by
    intro o o' hne
    rw [← hr o, ← hr o']
    rcases hT.range_eq_or_disjoint (r o) (r o') with h | h
    · exact absurd (Subtype.ext (by rw [← hr o, ← hr o', h])) hne
    · exact h
  have hcover : ⋃ o : O, (o : Set X) = univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨x, hx, a, rfl⟩ := hcov c
    exact mem_iUnion.2 ⟨⟨range (E x), mem_image_of_mem _ hx⟩, mem_range_self a⟩
  have hdecomp : ∀ {ν₀ : ∀ x, Measure (Y x)} {μ₀ : Measure X}, IsGlued E ν₀ μ₀ →
      ∀ {C : Set X}, MeasurableSet C → μ₀ C = ∑' o : O, ν₀ (r o) (E (r o) ⁻¹' C) := by
    intro ν₀ μ₀ hg₀ C hC
    have hC' : C = ⋃ o : O, C ∩ (o : Set X) := by
      rw [← inter_iUnion, hcover, inter_univ]
    conv_lhs => rw [hC']
    rw [measure_iUnion]
    · refine tsum_congr fun o => ?_
      rw [← hr o]
      exact hg₀.measure_image_preimage (r o) hC
    · exact fun o o' hne => (hdisj hne).mono inter_subset_right inter_subset_right
    · intro o
      rw [← hr o]
      exact hC.inter (hg₀.1 (r o)).isOpen_range.measurableSet
  rw [hdecomp hg hB, hdecomp hg' hB']
  exact tsum_congr fun o => h (r o)

/-- The measure of a Borel set is determined by the measures of its preimages in the
charts. -/
theorem IsGlued.measure_eq_of_preimage (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) {B B' : Set X}
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : ∀ x, ν x (E x ⁻¹' B) = ν x (E x ⁻¹' B')) : μ B = μ B' :=
  hg.measure_eq_measure_of_preimage hT hg hS hcov hB hB' h

/-- A glued measure is determined by the charts and the chart measures. -/
theorem IsGlued.measure_eq {μ' : Measure X} (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hg' : IsGlued E ν μ') (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) :
    μ = μ' :=
  Measure.ext fun _ hB => hg.measure_eq_measure_of_preimage hT hg' hS hcov hB hB fun _ => rfl

theorem IsGlued.isOpenPosMeasure (hg : IsGlued E ν μ) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c)
    (hν : ∀ x, (ν x).IsOpenPosMeasure) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨c, hc⟩ := hne
  obtain ⟨x, -, a, rfl⟩ := hcov c
  have := hν x
  have hpos : ν x (E x ⁻¹' U) ≠ 0 :=
    (hU.preimage (hg.1 x).continuous).measure_ne_zero (ν x) ⟨a, hc⟩
  intro h0
  apply hpos
  rw [← hg.measure_image_preimage x hU.measurableSet]
  exact measure_mono_null inter_subset_left h0

omit [BorelSpace X] in
theorem IsGlued.isFiniteMeasureOnCompacts [∀ x, T2Space (Y x)] (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) (hν : ∀ x, IsFiniteMeasureOnCompacts (ν x)) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ι => range (E x))
    (fun x => (hg.1 x).isOpen_range) (fun c _ => by
      obtain ⟨x, -, a, rfl⟩ := hcov c
      exact mem_iUnion.2 ⟨x, mem_range_self a⟩)
  have hsub : K ⊆ ⋃ x ∈ t, K ∩ range (E x) := by
    intro c hc
    obtain ⟨x, hx, hcx⟩ := mem_iUnion₂.1 (ht hc)
    exact mem_iUnion₂.2 ⟨x, hx, hc, hcx⟩
  refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_biUnion_finset_le t _) ?_)
  refine ENNReal.sum_lt_top.2 fun x _ => ?_
  have := hν x
  have hKx : IsCompact (K ∩ range (E x)) := hK.inter_right (hg.isClosed_range hT hcov x)
  have hpre : IsCompact (E x ⁻¹' K) := by
    have := (hg.1 x).isInducing.isCompact_preimage' hKx inter_subset_right
    rwa [preimage_inter, preimage_range, inter_univ] at this
  rw [← image_preimage_eq_inter_range, ← hg.2 x _ hpre.measurableSet]
  exact hpre.measure_lt_top

/-- The glued measure is regular. -/
theorem IsGlued.regular [∀ x, T2Space (Y x)] [∀ x, LocallyCompactSpace (Y x)]
    [∀ x, SecondCountableTopology (Y x)] (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c)
    (hν : ∀ x, IsFiniteMeasureOnCompacts (ν x)) : μ.Regular := by
  have := hg.t2Space hT hcov
  have := hg.locallyCompactSpace hcov
  have := hg.secondCountableTopology hS hcov
  have := hg.isFiniteMeasureOnCompacts hT hcov hν
  infer_instance

/-- Maps that are measure preserving homeomorphisms in every chart are continuous and
measure preserving. -/
theorem IsGlued.continuous_measurePreserving (hT : Transitions E ν) (hg : IsGlued E ν μ)
    (hS : S.Countable) (hcov : ∀ c, ∃ x ∈ S, ∃ a, E x a = c) (T : X → X)
    (R : ∀ x, Y x ≃ₜ Y x) (hR : ∀ x, MeasurePreserving (R x) (ν x) (ν x))
    (hTR : ∀ x a, T (E x a) = E x (R x a)) :
    Continuous T ∧ MeasurePreserving T μ μ := by
  have hcont : Continuous T := by
    refine continuous_def.2 fun U hU => ?_
    have hpre : T ⁻¹' U = ⋃ x, E x '' (R x ⁻¹' (E x ⁻¹' U)) := by
      ext c
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · intro hc
        obtain ⟨x, -, a, rfl⟩ := hcov c
        exact ⟨x, a, by rwa [← hTR], rfl⟩
      · rintro ⟨x, a, ha, rfl⟩
        rwa [hTR]
    rw [hpre]
    exact isOpen_iUnion fun x =>
      (hg.1 x).isOpenMap _ ((hU.preimage (hg.1 x).continuous).preimage (R x).continuous)
  refine ⟨hcont, hcont.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hcont.measurable hB]
  refine hg.measure_eq_of_preimage hT hS hcov (hcont.measurable hB) hB fun x => ?_
  have hpre : E x ⁻¹' (T ⁻¹' B) = R x ⁻¹' (E x ⁻¹' B) := by
    ext a
    simp only [mem_preimage, hTR]
  rw [hpre]
  exact (hR x).measure_preimage ((hg.1 x).continuous.measurable hB).nullMeasurableSet

end Glued

end Langlands.OrbitGluing
