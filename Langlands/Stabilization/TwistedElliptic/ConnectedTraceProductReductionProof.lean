import Langlands.Stabilization.TwistedElliptic.IntrinsicTraceProduct
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Functoriality of adelic trace products for closed embeddings -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TraceDensity

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace TraceDensity

section Groups

variable {B C : Type v} [Group B] [Group C] [TopologicalSpace B] [TopologicalSpace C]
  {S : Subgroup B} {T : Subgroup C}

/-- Restrict an embedding to subgroups on which it is onto. -/
private theorem restrict_equiv (f : B →ₜ* C) (hf : IsEmbedding f)
    (h : ∀ x, f x ∈ T ↔ x ∈ S) (hr : ∀ y ∈ T, ∃ x, f x = y) :
    ∃ e : S ≃ₜ* T, ∀ x, (e x).val = f x.val := by
  choose g hg using fun y : T => hr y.val y.property
  have hc : Continuous g := by
    apply hf.isInducing.continuous_iff.mpr
    rw [show f ∘ g = (Subtype.val : T → C) from funext hg]
    exact continuous_subtype_val
  let e : S ≃ₜ* T :=
    { toFun := fun x => ⟨_, (h x.val).mpr x.property⟩
      invFun := fun y => ⟨g y, (h _).mp (by rw [hg]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (hf.injective (hg ⟨_, (h x.val).mpr x.property⟩))
      right_inv := fun y => Subtype.ext (hg y)
      map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hc.subtype_mk _ }
  exact ⟨e, fun _ => rfl⟩

/-- Thicken the image to an ambient compact neighbourhood without changing
    its intersection with the subgroup. -/
private theorem extend_compact_nhds [LocallyCompactSpace C]
    (f : B →ₜ* C) (hf : IsEmbedding f) {D : Set B} (hc : IsCompact D) (hD : D ∈ 𝓝 1) :
    ∃ E : Set C, IsCompact E ∧ E ∈ 𝓝 1 ∧ f ⁻¹' E = D := by
  rw [hf.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at hD
  obtain ⟨U, hu, hU⟩ := hD
  obtain ⟨K, hk, hK, hkc⟩ := local_compact_nhds hu
  refine ⟨K ∪ f '' D, hkc.union (hc.image f.continuous),
    mem_of_superset hk Set.subset_union_left, ?_⟩
  rw [Set.preimage_union, Set.preimage_image_eq D hf.injective]
  exact Set.union_eq_self_of_subset_left ((Set.preimage_mono hK).trans hU)

variable {K : Type u} [NontriviallyNormedField K] {n d : ℕ}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}

/-- With unchanged matrices the same derivatives work in the image chart. -/
private def Chart.relabel (c : Chart S M d) (e : S ≃ₜ* T)
    (he : ∀ x : S, N (e x).val = M x.val) : Chart T N d where
  param x := e (c.param x)
  origin := by rw [c.origin, map_one]
  radius := c.radius
  positive := c.positive
  chart := e.toHomeomorph.isOpenEmbedding.comp c.chart
  deriv := c.deriv
  strict i j := by
    simp only [he]
    exact c.strict i j

/-- Transport both the existence of a chart and the limit for every chart. -/
theorem LocalTraceMeasure.map_equiv [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace C] [BorelSpace C] {mult : ℕ} {vol : ℕ → ℝ → ℝ} {m : Measure S}
    (hm : LocalTraceMeasure S M mult vol m) (e : S ≃ₜ* T)
    (he : ∀ x : S, N (e x).val = M x.val) : LocalTraceMeasure T N mult vol (m.map e) := by
  constructor
  · obtain ⟨d, c, hc⟩ := hm.1
    exact ⟨d, c.relabel e he, hc⟩
  intro d c hc
  have hi (y : T) : M (e.symm y).val = N y.val := by rw [← he, e.apply_symm_apply]
  let c' := c.relabel e.symm hi
  have ht (r : ℝ) : e ⁻¹' (Subtype.val ⁻¹' c.tube {1} r) = Subtype.val ⁻¹' c'.tube {1} r := by
    ext x
    simp only [Chart.tube, c', Chart.relabel, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left, mul_one]
    constructor
    · rintro ⟨y, hy, h⟩
      have h' : e x = c.param y := Subtype.ext h
      exact ⟨y, hy, by rw [← h', e.symm_apply_apply]⟩
    · rintro ⟨y, hy, h⟩
      have h' : x = e.symm (c.param y) := Subtype.ext h
      exact ⟨y, hy, by rw [h', e.apply_symm_apply]⟩
  have hme : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  simp_rw [hme.map_apply, ht]
  exact hm.2 d c' hc

end Groups

variable {F : Type u} [Field F] [NumberField F]
  {A H : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
/-- A box in the image pulls back factor by factor. The values of the
    indexing function away from the finite set never enter the product. -/
private theorem preimage_box_of_embedding {B C : Type v} [Group B] [Group C]
    [TopologicalSpace B] [TopologicalSpace C] (f : B →ₜ* C) (hf : IsEmbedding f)
    (s : Finset (Place F)) (D : Set C) (U : Place F → ℝ → Set C) (r : ℝ)
    (hD : D ⊆ Set.range f) (hU : ∀ p ∈ s, U p r ⊆ Set.range f) :
    f ⁻¹' box s D U r = box s (f ⁻¹' D) (fun p r => f ⁻¹' U p r) r := by
  ext z
  constructor
  · rintro ⟨c, hc, k, hk, hz⟩
    obtain ⟨b, rfl⟩ := hD hc
    let l := Function.invFun f ∘ k
    have hl (p) (hp : p ∈ s) : f (l p) = k p := Function.invFun_eq (hU p hp (hk p hp))
    refine ⟨b, hc, l, ?_, ?_⟩
    · intro p hp
      change f (l p) ∈ U p r
      rw [hl p hp]
      exact hk p hp
    have he : s.toList.map (f ∘ l) = s.toList.map k :=
      List.map_congr_left fun p hp => hl p (Finset.mem_toList.mp hp)
    apply hf.injective
    rw [map_mul, map_list_prod, List.map_map, he, hz]
  · rintro ⟨b, hb, k, hk, hz⟩
    exact ⟨f b, hb, f ∘ k, hk, by rw [hz, map_mul, map_list_prod, List.map_map]⟩

section Closed

variable (a : A ⟶ H) (ha : IsClosedSubgroup a)

local notation "j" => AdelicGroupPoints.map F A H a
local notation "A₀" => (⊤ : Subgroup (AdelicGroupPoints F A))
local notation "H₀" => adelicImage a

include ha in
private theorem trivial_at_map (x : AdelicGroupPoints F A) (p : Place F) :
    AdelicGroupPoints.atPlace F H p (j x) = 1 ↔ AdelicGroupPoints.atPlace F A p x = 1 := by
  rw [AdelicGroupPoints.atPlace_map]
  have : Mono a.hom.hom := ha.mono_overHom
  apply map_eq_one_iff
  exact fun _ _ h => (cancel_mono a.hom.hom).mp h

include ha in
private theorem mem_atOnly_map (x : AdelicGroupPoints F A) (p : Place F) :
    j x ∈ atOnly H₀ p ↔ x ∈ atOnly A₀ p := by
  rw [mem_atOnly, mem_atOnly]
  have hx : j x ∈ H₀ := ⟨x, rfl⟩
  simp only [hx, Subgroup.mem_top, trivial_at_map a ha]

include ha in
private theorem mem_outside_map (x : AdelicGroupPoints F A) (s : Finset (Place F)) :
    j x ∈ outside H₀ s ↔ x ∈ outside A₀ s := by
  rw [mem_outside, mem_outside]
  have hx : j x ∈ H₀ := ⟨x, rfl⟩
  simp only [hx, Subgroup.mem_top, trivial_at_map a ha]

variable {n : ℕ} (ρ : MatrixRepresentation H (Fin n))

private theorem matrix_map (p : Place F) (x : AdelicGroupPoints F A) :
    ρ.affineMatrix (placeCompletion F p) (AdelicGroupPoints.atPlace F H p (j x)) =
      (ρ.restrict a).affineMatrix (placeCompletion F p) (AdelicGroupPoints.atPlace F A p x) := by
  rw [AdelicGroupPoints.atPlace_map, MatrixRepresentation.affineMatrix_restrict,
    GroupScheme.affinePointsTarget_apply]

private theorem traceMeasureAt_map
    (e : ∀ p, atOnly A₀ p ≃ₜ* atOnly H₀ p) (he : ∀ p x, (e p x).val = j x.val)
    {vol : Place F → ℕ → ℝ → ℝ} {dm : ∀ p, Measure (atOnly A₀ p)} (p : Place F)
    (h : TraceMeasureAt A₀ (ρ.restrict a) vol dm p) :
    TraceMeasureAt H₀ ρ vol (fun q => (dm q).map (e q)) p := by
  have heq (q) (x : atOnly A₀ q) :
      (ρ.affineMatrix (placeCompletion F q) (AdelicGroupPoints.atPlace F H q (e q x).val)).val =
        ((ρ.restrict a).affineMatrix (placeCompletion F q)
          (AdelicGroupPoints.atPlace F A q x.val)).val := by
    rw [he, matrix_map]
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalTraceMeasure.map_equiv (K := w.Completion) h (e _) (heq (.inl w))
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalTraceMeasure.map_equiv (K := FiniteCompletion F v) h (e _) (heq (.inr v))

variable
  (e : (⊤ : Subgroup (AdelicGroupPoints F A)) ≃ₜ* adelicImage a)
  (he : ∀ x, (e x).val = AdelicGroupPoints.map F A H a x.val)
  (l : ∀ p, atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p ≃ₜ* atOnly (adelicImage a) p)
  (hl : ∀ p x, (l p x).val = AdelicGroupPoints.map F A H a x.val)
  (o : ∀ s, outside (⊤ : Subgroup (AdelicGroupPoints F A)) s ≃ₜ* outside (adelicImage a) s)
  (ho : ∀ s x, (o s x).val = AdelicGroupPoints.map F A H a x.val)
  {m : Measure (⊤ : Subgroup (AdelicGroupPoints F A))}
  {dm : ∀ p, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)} (b : BoxMeasures m dm)

include he in
private theorem map_val :
    (m.map e).map Subtype.val = (m.map Subtype.val).map j := by
  have em : Measurable e := e.continuous.measurable
  have jm : Measurable j := (j).continuous.measurable
  rw [Measure.map_map measurable_subtype_coe em,
    Measure.map_map jm measurable_subtype_coe]
  rw [show (Subtype.val : H₀ → _) ∘ e = j ∘ Subtype.val from funext he]

include hl in
private theorem sliceMass_map (p : Place F) (U : Set (AdelicGroupPoints F H)) :
    sliceMass (fun q => (dm q).map (l q)) p U = sliceMass dm p (j ⁻¹' U) := by
  have hme : MeasurableEmbedding (l p) :=
    (l p).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : l p ⁻¹' (Subtype.val ⁻¹' U) = Subtype.val ⁻¹' (j ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, hl]
  rw [sliceMass, hme.map_apply, hpre, sliceMass]

include ho in
private theorem outside_preimage (hj : IsEmbedding j) (s : Finset (Place F))
    (D : Set (outside H₀ s)) :
    j ⁻¹' (Subtype.val '' D) = Subtype.val '' (o s ⁻¹' D) := by
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, rfl⟩ := (o s).surjective y
    exact ⟨z, hy, hj.injective ((ho s z).symm.trans h)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨o s z, hz, ho s z⟩

variable [IsAffine A.X.left] [IsAffine H.X.left]

include ha he hl ho in
private theorem map_boxes [LocallyOfFiniteType H.X.hom] (hb : b.UnitLimit) :
    ∃ b' : BoxMeasures (m.map e) (fun p => (dm p).map (l p)), b'.UnitLimit := by
  have : IsClosedImmersion a.hom.hom.left := ha
  have hj := AdelicGroupPoints.isClosedEmbedding_map F A H a
  have hme (s) : MeasurableEmbedding (o s) :=
    (o s).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨⟨hj.isClosed_range, ?_, fun s => (b.away s).map (o s), ?_, ?_⟩, ?_⟩
  · intro p
    have := b.slice_haar p
    infer_instance
  · intro s
    have := b.away_haar s
    infer_instance
  · intro s D U r hU
    have hD : Subtype.val '' D ⊆ Set.range j := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property.1
    have hR : ∀ p ∈ s, U p r ⊆ Set.range j := fun p hp _ hx => (hU p hp hx).1
    rw [map_val a e he, hj.measurableEmbedding.map_apply,
      preimage_box_of_embedding j hj.isEmbedding s _ _ _ hD hR,
      outside_preimage a o ho hj.isEmbedding, b.formula, (hme s).map_apply]
    · exact congrArg (fun t : ℝ => (b.away s (o s ⁻¹' D)).toReal * t)
        (Finset.prod_congr rfl fun p _ => (sliceMass_map a l hl p _).symm)
    · exact fun p hp x hx => (mem_atOnly_map a ha x p).mp (hU p hp hx)
  · obtain ⟨D, hc, hD, hlim⟩ := hb
    obtain ⟨E, hec, hE, hpre⟩ := extend_compact_nhds j hj.isEmbedding hc hD
    refine ⟨E, hec, hE, hlim.congr' (Eventually.of_forall fun s => ?_)⟩
    have heq : o s ⁻¹' (Subtype.val ⁻¹' E) = Subtype.val ⁻¹' D := by
      rw [← hpre]
      ext x
      simp only [Set.mem_preimage, ho]
    change _ = (((b.away s).map (o s)) (Subtype.val ⁻¹' E)).toReal
    rw [(hme s).map_apply, heq]

include ha in
/-- Push a trace product on the entire adelic group through a closed
    inclusion. The family of parameter volumes stays fixed. -/
theorem IsTraceProduct.map_closed [LocallyOfFiniteType H.X.hom]
    {vol : Place F → ℕ → ℝ → ℝ} {da : AdelicMeasure A}
    (h : IsTraceProduct A₀ (ρ.restrict a) vol da) : IsTraceProduct H₀ ρ vol (da.map j) := by
  have : IsClosedImmersion a.hom.hom.left := ha
  have hj := (AdelicGroupPoints.isClosedEmbedding_map F A H a).isEmbedding
  obtain ⟨e, he⟩ := restrict_equiv (S := A₀) (T := H₀) j hj
    (fun x => iff_of_true ⟨x, rfl⟩ (Subgroup.mem_top _)) (fun _ h => h)
  choose l hl using fun p => restrict_equiv j hj (fun x => mem_atOnly_map a ha x p)
    (fun _ h => h.1)
  choose o ho using fun s => restrict_equiv j hj (fun x => mem_outside_map a ha x s)
    (fun _ h => h.1)
  obtain ⟨m, dm, b, hm, hmap, hlocal, hb⟩ := h
  obtain ⟨b', hb'⟩ := map_boxes a ha e he l hl o ho b hb
  refine ⟨m.map e, fun p => (dm p).map (l p), b', inferInstance, ?_,
    fun p => traceMeasureAt_map a ρ l hl p (hlocal p), hb'⟩
  rw [map_val a e he, hmap]

end Closed
end TraceDensity

/-- Restrict the matrix representation before constructing the measure. -/
theorem connectedTraceProductReduction : ConnectedTraceProductReductionStatement.{u} := by
  intro h F _ _ G hG
  obtain ⟨vol, hvol⟩ := h hG
  refine ⟨vol, ?_⟩
  intro A hA hχ v hv hord H hH a ha n ρ hρ
  have := hA.isAffineHom
  have := hH.isAffineHom
  have := hH.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨da, hda, hprod⟩ := hvol hA hχ v hv hord n (ρ.restrict a) (ha.comp hρ)
  exact ⟨da, hda, IsTraceProduct.map_closed a ha ρ hprod⟩

end Langlands.Stabilization.TwistedElliptic
