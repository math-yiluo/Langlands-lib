import Langlands.TraceFormula.TwistedDiscrete.ParametricTestSlices
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.InfiniteAdelicLeviEnveloping

/-! # Elliptic estimates for weighted translates restricted to a closed subgroup -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open AlgebraicGeometry CategoryTheory Filter NumberField Topology Set IsDedekindDomain
open scoped CategoryTheory.MonObj ContDiff Manifold
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {Z : Type*} [TopologicalSpace Z] {d e n : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Bf" => FiniteAdelicGroupPoints F M
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "I" => 𝓘(ℝ, smoothModel F d)
local notation "J" => 𝓘(ℝ, smoothModel F e)

private theorem uniform_conjugation {D C : Type*} [TopologicalSpace D] [Group C]
    [TopologicalSpace C] [IsTopologicalGroup C] {π : D → C} (hp : Continuous π) {S : Set D} (hS : IsCompact S)
    {U : Subgroup C} (hU : IsOpen (U : Set C)) :
    ∀ᶠ l in 𝓝 (1 : C), ∀ g ∈ S, (π g)⁻¹ * l * π g ∈ U := by
  let c : D × C → C := fun p => (π p.1)⁻¹ * p.2 * π p.1
  have hc : Continuous c := ((hp.comp continuous_fst).inv.mul continuous_snd).mul
    (hp.comp continuous_fst)
  have h : S ×ˢ ({1} : Set C) ⊆ c ⁻¹' (U : Set C) := by
    rintro ⟨g, l⟩ ⟨_, hl⟩
    change l = 1 at hl
    simp [c, hl]
  obtain ⟨V, W, _, hW, hV, h1, hw⟩ := generalized_tube_lemma hS isCompact_singleton
    (hU.preimage hc) h
  filter_upwards [hW.mem_nhds (h1 (mem_singleton 1))] with l hl g hg
  exact hw (show (g, l) ∈ V ×ˢ W from ⟨hV hg, hl⟩)

/-- A common right level and common compact support give a common left level.
The argument also treats points entering the support under the left translation. -/
theorem exists_common_left_level [LocallyOfFiniteType G.X.hom] {Idx : Type*} (q : Idx → A → ℂ)
    {S : Set A} (hS : IsCompact S) (hs : ∀ i, tsupport (q i) ⊆ S)
    {U : Subgroup Af} (hU : IsOpen (U : Set Af))
    (hu : ∀ i, ∀ l ∈ U, ∀ g, q i (g * ofFinite F G l) = q i g) :
    ∃ V : OpenSubgroup Af, IsCompact (V : Set Af) ∧
      ∀ i, ∀ l ∈ V, ∀ g, q i (ofFinite F G l * g) = q i g := by
  obtain ⟨V, hV, hv⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (uniform_conjugation (finite F G).continuous hS hU)
  have step (i : Idx) (l : Af) (hl : l ∈ V) (g : A) (hg : g ∈ S) :
      q i (ofFinite F G l * g) = q i g := by
    have h := hu i ((finite F G g)⁻¹ * l * finite F G g) (hv hl g hg) g
    rwa [← finite_conjugation, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
  refine ⟨V, hV, fun i l hl g => ?_⟩
  by_cases hg : g ∈ S
  · exact step i l hl g hg
  by_cases hlg : ofFinite F G l * g ∈ S
  · simpa only [map_inv, inv_mul_cancel_left] using (step i _ (V.inv_mem hl) _ hlg).symm
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hlg (hs i h)),
      image_eq_zero_of_notMem_tsupport (fun h => hg (hs i h))]

private theorem locally_fixed_slice {f : A → ℂ} (hf : IsAdelicSmoothFunction F G f) (y : Af) :
    ∀ᶠ y' in 𝓝 y, ∀ x : G∞, f (pair F G x y') = f (pair F G x y) := by
  obtain ⟨U, hU, hu⟩ := hf.2.2
  have h : Continuous (fun t : Af => y⁻¹ * t) := continuous_const.mul continuous_id
  filter_upwards [(h.tendsto y).eventually (hU.eventually_mem (by simp))] with t ht x
  simpa only [ofFinite_eq_pair, pair_mul, mul_one, mul_inv_cancel_left] using
    hu _ ht (pair F G x y)

variable (j : M ⟶ G) (f : CompactTest F G) {a b : Z → AdelicGroupPoints F G}
  {w : AdelicGroupPoints F M → ℂ}

private theorem restricted_support [IsClosedImmersion j.hom.hom.left] [CompactSpace Z]
    (ha : Continuous a) (hb : Continuous b) (w : B → ℂ) :
    ∃ S : Set B, IsCompact S ∧ ∀ z,
      tsupport (fun m => w m * f.val (a z * AdelicGroupPoints.map F M G j m * b z)) ⊆ S := by
  let c : Z × A → A := fun p => (a p.1)⁻¹ * p.2 * (b p.1)⁻¹
  have hc : Continuous c := ((ha.comp continuous_fst).inv.mul continuous_snd).mul
    (hb.comp continuous_fst).inv
  have hS := (isClosedEmbedding_map F M G j).isCompact_preimage
    ((isCompact_univ.prod f.property.2.1.isCompact).image hc)
  refine ⟨_, hS, fun z => closure_minimal ?_ hS.isClosed⟩
  intro m hm
  have hn : f.val (a z * AdelicGroupPoints.map F M G j m * b z) ≠ 0 := (mul_ne_zero_iff.mp hm).2
  refine ⟨(z, a z * AdelicGroupPoints.map F M G j m * b z), ⟨mem_univ _, subset_tsupport _ hn⟩, ?_⟩
  simp only [c, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right]

private theorem restricted_right_level [LocallyOfFiniteType M.X.hom] [CompactSpace Z]
    (a : Z → A) (hb : Continuous b) (hw : IsAdelicSmoothFunction F M w) :
    ∃ U : Subgroup Bf, IsOpen (U : Set Bf) ∧ ∀ z, ∀ l ∈ U, ∀ m,
      w (m * ofFinite F M l) * f.val (a z * AdelicGroupPoints.map F M G j (m * ofFinite F M l) * b z) =
        w m * f.val (a z * AdelicGroupPoints.map F M G j m * b z) := by
  obtain ⟨U, hU, hu⟩ := f.property.1.2.2
  obtain ⟨V, hV, hv⟩ := hw.2.2
  let c : Bf → Af := fun l => finite F G (AdelicGroupPoints.map F M G j (ofFinite F M l))
  have hc : Continuous c := (finite F G).continuous.comp
    ((AdelicGroupPoints.map F M G j).continuous.comp (ofFinite F M).continuous)
  have hc1 : c 1 = 1 := by simp only [c, map_one]
  have ht := (show Tendsto c (𝓝 1) (𝓝 1) by rw [← hc1]; exact hc.tendsto 1).eventually
    (uniform_conjugation (finite F G).continuous (isCompact_range hb) hU)
  obtain ⟨W, _, hW⟩ := (finiteAdelicGroupCompactOpenBasis F M).2.mem_iff.mp
    (inter_mem (hV.mem_nhds V.one_mem) ht)
  refine ⟨W.toSubgroup, W.isOpen, fun z l hl m => ?_⟩
  obtain ⟨hlV, hlU⟩ := hW hl
  have hj : ofFinite F G (c l) = AdelicGroupPoints.map F M G j (ofFinite F M l) := by
    simp only [c, ofFinite_eq_pair, map_pair, finite_pair, map_one]
  have h := hu ((finite F G (b z))⁻¹ * c l * finite F G (b z)) (hlU (b z) (mem_range_self z)) (a z * AdelicGroupPoints.map F M G j m * b z)
  rw [← finite_conjugation, hj, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right, mul_assoc (a z) (AdelicGroupPoints.map F M G j m)] at h
  rw [hv _ hlV, map_mul, h]

/-- Restrict the two-sided translate of an adelic test along a group homomorphism
and multiply by a weight on the source. -/
def translatedRestriction (w : B → ℂ) (a b : Z → A) (z : Z) (m : B) : ℂ :=
  w m * f.val (a z * AdelicGroupPoints.map F M G j m * b z)

variable (hG : SmoothOfRelativeDimension d G.X.hom) (hM : SmoothOfRelativeDimension e M.X.hom)

private theorem restricted_slices (ha : Continuous a) (hb : Continuous b)
    (hw : IsAdelicSmoothFunction F M w) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hG
    letI := smoothChartedSpace F M hM
    ∀ p : Z × Bf, ∃ φ : (G∞ × G∞) × M∞ → ℂ,
      ContMDiff (((I).prod I).prod J) 𝓘(ℝ, ℂ) ∞ φ ∧ ∀ᶠ q in 𝓝 p, ∀ x : M∞,
        translatedRestriction j f w a b q.1 (pair F M x q.2) =
          φ ((infinite F G (a q.1), infinite F G (b q.1)), x) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F G hG
  intro p
  let ji : M∞ → G∞ := M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
  let r : (G∞ × G∞) × M∞ → G∞ := fun u => u.1.1 * ji u.2 * u.1.2
  have hj : ContMDiff J I ∞ ji := contMDiff_affinePointsTarget F hM hG j
  have hr : ContMDiff (((I).prod I).prod J) I ∞ r :=
    ((contMDiff_fst.comp contMDiff_fst).mul (hj.comp contMDiff_snd)).mul
      (contMDiff_snd.comp contMDiff_fst)
  let c : Z × Bf → Af := fun q => finite F G
    (a q.1 * AdelicGroupPoints.map F M G j (ofFinite F M q.2) * b q.1)
  have hc : Continuous c := (finite F G).continuous.comp
    (((ha.comp continuous_fst).mul ((AdelicGroupPoints.map F M G j).continuous.comp
      ((ofFinite F M).continuous.comp continuous_snd))).mul (hb.comp continuous_fst))
  have hws := (isPlotSmooth_iff_contMDiff F M hM _).mp (hw.2.1 p.2)
  have hfs := (isPlotSmooth_iff_contMDiff F G hG _).mp (f.property.1.2.1 (c p))
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_mul
  refine ⟨_, hmul.contMDiff.comp ((hws.comp contMDiff_snd).prodMk_space (hfs.comp hr)), ?_⟩
  filter_upwards [(continuous_snd.tendsto p).eventually (locally_fixed_slice hw p.2),
    (hc.tendsto p).eventually (locally_fixed_slice f.property.1 (c p))] with q hq ht x
  unfold translatedRestriction
  rw [hq x, ← pair_projections F G (a q.1 * _ * b q.1)]
  have he : finite F G (a q.1 * AdelicGroupPoints.map F M G j (pair F M x q.2) * b q.1) = c q := by
    simp only [c, map_mul, finite_map, finite_pair, finite_ofFinite]
  rw [he, ht]
  simp only [map_mul, infinite_map', infinite_pair]
  rfl

/-- A compact family of two-sided translates restricted along a closed immersion,
with any smooth adelic weight, gives tests with simultaneous control of all
elliptic iterates. The same tests work for every frame. -/
theorem exists_translatedRestriction_family [IsClosedImmersion j.hom.hom.left]
    [LocallyOfFiniteType M.X.hom] [CompactSpace Z] (ha : Continuous a) (hb : Continuous b)
    (hw : IsAdelicSmoothFunction F M w) (hG : SmoothOfRelativeDimension d G.X.hom)
    (hM : SmoothOfRelativeDimension e M.X.hom) :
    ∃ t : Z → CompactTest F M, (∀ z, (t z).val = translatedRestriction j f w a b z) ∧
      ∀ {n : ℕ} (X : Fin n → smoothModel F e), IsEllipticTestFamily hM X t := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F G hG
  let q := translatedRestriction j f w a b
  obtain ⟨S, hS, hsub⟩ := restricted_support j f ha hb w
  obtain ⟨U, hU, hu⟩ := restricted_right_level j f a hb hw
  obtain ⟨V, hV, hv⟩ := exists_common_left_level q hS hsub hU hu
  have hs := restricted_slices j f hG hM ha hb hw
  let θ := fun z => (infinite F G (a z), infinite F G (b z))
  have hθ : Continuous θ := ((infinite F G).continuous.comp ha).prodMk
    ((infinite F G).continuous.comp hb)
  have htest (z : Z) : IsAdelicTestFunction F M (q z) := by
    refine ⟨⟨hw.1.mul (f.property.1.1.comp ((continuous_const.mul
      (AdelicGroupPoints.map F M G j).continuous).mul continuous_const)), ?_, U, hU, hu z⟩,
      hS.of_isClosed_subset (isClosed_tsupport _) (hsub z), V.toSubgroup, V.isOpen, hv z⟩
    intro y
    obtain ⟨φ, hφ, he⟩ := hs (z, y)
    apply (isPlotSmooth_iff_contMDiff F M hM _).mpr
    have h : ContMDiff J (((I).prod I).prod J) ∞ (fun x : M∞ => (θ z, x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hφ.comp h).congr fun x => he.self_of_nhds x
  let t : Z → CompactTest F M := fun z => ⟨q z, htest z⟩
  have ht : HasSmoothTestSlices hM ((I).prod I) θ t := hs
  refine ⟨t, fun z => rfl, fun X => ht.family hθ X hV ?_ hS hsub⟩
  rintro z _ ⟨l, hl, rfl⟩
  exact hv z l hl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
