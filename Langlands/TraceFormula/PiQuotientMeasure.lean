import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.RegularTransferMeasures
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Quotient measures on finite products of groups

Let `C` be a subgroup of a finite product `∏ G_i` of locally compact, second countable,
Hausdorff topological groups whose members are the families with `x_i ∈ C'_i` for closed
subgroups `C'_i ≤ G_i`. The left coset space `C \ ∏ G_i` is homeomorphic to `∏ C'_i \ G_i`
(`piLeftQuotientHomeomorph`), and `C` is isomorphic to `∏ C'_i` as a topological group
(`piSubgroupEquiv`).

For right-invariant Haar measures `μC'_i` on the `C'_i`, the product measure transported to `C`
is a right-invariant Haar measure whose image in `∏ G_i` is the product of the images of the
`μC'_i` (`exists_piSubgroupMeasure`).

Let `μ_i` be Haar measures on the `G_i`, `μC'_i` right-invariant measures on the `C'_i` that are
finite on compact sets and positive on nonempty open sets, and `μC` such a measure on `C` whose
image in `∏ G_i` is the product of the images of the `μC'_i`. If `ν'_i` is compatible with
`(μ_i, μC'_i)` and `ν` with `(∏ μ_i, μC)`, then the homeomorphism carries `ν` to the product
`∏ ν'_i` (`measurePreserving_piLeftQuotientHomeomorph`).

Given right-invariant Haar measures `μ_i` on the `G_i` and `μC'_i` on the `C'_i` and quotient
measures `ν'_i` compatible with `(μ_i, μC'_i)`, `exists_compatible_piLeftQuotient` supplies a
right-invariant Haar measure `μC` on `C` whose image in `∏ G_i` is the product of the images of
the `μC'_i`, and a quotient measure `ν` compatible with `(∏ μ_i, μC)` that the homeomorphism
carries to `∏ ν'_i`.

The private lemmas `compactPiProduct`, `measure_openPi_le_of_tensor_integrals_eq` and
`eq_pi_of_tensor_integrals_eq` repeat the private lemmas of the same names in
`Langlands.TraceFormula.PiTwistedOrbitalIntegralProof`, and the proof of
`measurePreserving_piLeftQuotientHomeomorph` follows the identification of the quotient measure
in the proof of `piTwistedOrbitalIntegral` there, with the twisted centralizer replaced by a
subgroup `C` given by the membership condition.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

open MeasureTheory Topology
open Langlands.QuotientIntegration
open scoped CompactlySupported

universe u w

section CompactTests

variable {ι : Type w} [Fintype ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- The product of compactly supported coordinate tests, as a compactly supported test. -/
private def compactPiProduct (f : ∀ i, C_c(X i, ℝ)) : C_c((∀ i, X i), ℝ) where
  toFun x := ∏ i, f i (x i)
  continuous_toFun := continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  hasCompactSupport' := by
    classical
    refine HasCompactSupport.intro' (isCompact_univ_pi fun i => (f i).hasCompactSupport)
      (isClosed_set_pi fun i _ => isClosed_tsupport (f i)) ?_
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ tsupport (f i) := by simpa [Set.mem_pi] using hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

variable [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
  [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- Equal integrals of compact product tests bound the regular measure of each open
rectangle by the other measure of that rectangle. -/
private theorem measure_openPi_le_of_tensor_integrals_eq
    (ρ τ : Measure (∀ i, X i)) [ρ.Regular]
    (htensor : ∀ f : ∀ i, C_c(X i, ℝ),
      (∫ x, compactPiProduct f x ∂ρ) = ∫ x, compactPiProduct f x ∂τ)
    (U : ∀ i, Set (X i)) (hU : ∀ i, IsOpen (U i)) :
    ρ (Set.pi Set.univ U) ≤ τ (Set.pi Set.univ U) := by
  classical
  have hopen : IsOpen (Set.pi Set.univ U) := isOpen_set_pi Set.finite_univ fun i _ => hU i
  rw [hopen.measure_eq_iSup_isCompact ρ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  have hproj (i : ι) : (fun x : (∀ i, X i) => x i) '' K ⊆ U i := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU hx i (Set.mem_univ i)
  choose f hone hzero hcompact hbound using fun i =>
    exists_continuous_one_zero_of_isCompact (hK.image (continuous_apply i))
      (hU i).isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr (hproj i))
  let φ (i : ι) : C_c(X i, ℝ) := ⟨f i, hcompact i⟩
  let F := compactPiProduct φ
  have hnonneg (x : ∀ i, X i) : 0 ≤ F x := Finset.prod_nonneg fun i _ => (hbound i (x i)).1
  have hle (x : ∀ i, X i) : F x ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hbound i (x i)).1) (fun i _ => (hbound i (x i)).2)
  have hFone (x : ∀ i, X i) (hx : x ∈ K) : F x = 1 :=
    Finset.prod_eq_one fun i _ => hone i ⟨x, hx, rfl⟩
  have hFzero (x : ∀ i, X i) (hx : x ∈ (Set.pi Set.univ U)ᶜ) : F x = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ U i := by simpa [Set.mem_pi] using hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hi)
  calc
    ρ K ≤ ENNReal.ofReal (∫ x, F x ∂ρ) :=
      (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport).measure_le_integral
        (ae_of_all _ hnonneg) (fun x hx => (hFone x hx).ge)
    _ = ENNReal.ofReal (∫ x, F x ∂τ) := congrArg ENNReal.ofReal (htensor φ)
    _ ≤ τ (Set.pi Set.univ U) :=
      integral_le_measure (fun x _ => hle x) (fun x hx => (hFzero x hx).le)

/-- A regular measure on a finite product with the same integrals of compact product tests as
a product of regular measures is that product. -/
private theorem eq_pi_of_tensor_integrals_eq
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).Regular] (ρ : Measure (∀ i, X i)) [ρ.Regular]
    (htensor : ∀ f : ∀ i, C_c(X i, ℝ),
      (∫ x, compactPiProduct f x ∂ρ) = ∫ x, compactPiProduct f x ∂Measure.pi ν) :
    ρ = Measure.pi ν := by
  let : ∀ i, SigmaFinite (ν i) := fun i => inferInstance
  let : (Measure.pi ν).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  symm
  refine Measure.pi_eq_generateFrom (C := fun i => {s : Set (X i) | IsOpen s})
    (fun i => (BorelSpace.measurable_eq (α := X i)).symm) (fun _ => isPiSystem_isOpen)
    (fun i => (ν i).finiteSpanningSetsInOpen) ?_
  intro U hU
  rw [← Measure.pi_pi ν U]
  exact le_antisymm (measure_openPi_le_of_tensor_integrals_eq ρ (Measure.pi ν) htensor U hU)
    (measure_openPi_le_of_tensor_integrals_eq (Measure.pi ν) ρ (fun f => (htensor f).symm) U hU)

end CompactTests

section Equivalences

variable {ι : Type w} {G : ι → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)]
  (C' : ∀ i, Subgroup (G i)) (C : Subgroup (∀ i, G i)) (hC : ∀ x, x ∈ C ↔ ∀ i, x i ∈ C' i)

include hC

/-- A subgroup of `∏ G_i` whose members are the families with `x_i ∈ C'_i` is the product
subgroup. -/
theorem eq_pi_of_forall_mem_iff : C = Subgroup.pi Set.univ C' := by
  ext x
  rw [hC x, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]

/-- The left coset space `C \ ∏ G_i` is `∏ C'_i \ G_i`, `[x] ↦ ([x_i])_i`. -/
def piLeftQuotientHomeomorph : LeftQuotient C ≃ₜ ∀ i, LeftQuotient (C' i) :=
  (Homeomorph.Quotient.congr (Homeomorph.refl _) (by
    intro x y
    change QuotientGroup.rightRel C x y ↔ QuotientGroup.rightRel (Subgroup.pi Set.univ C') x y
    rw [← eq_pi_of_forall_mem_iff C' C hC])).trans (leftQuotientPiHomeomorph C')

/-- `piLeftQuotientHomeomorph` on the class of `x`. -/
@[simp]
theorem piLeftQuotientHomeomorph_mk (x : ∀ i, G i) :
    piLeftQuotientHomeomorph C' C hC (Quotient.mk _ x) =
      fun i => (Quotient.mk _ (x i) : LeftQuotient (C' i)) :=
  rfl

/-- `C ≃ₜ* ∏ C'_i`, `x ↦ (x_i)_i`. -/
def piSubgroupEquiv : C ≃ₜ* ∀ i, C' i where
  toFun x i := ⟨x.1 i, (hC x.1).1 x.2 i⟩
  invFun y := ⟨fun i => (y i).1, (hC _).2 fun i => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

/-- The coordinates of `piSubgroupEquiv` in the `G_i`. -/
@[simp]
theorem piSubgroupEquiv_apply_coe (x : C) (i : ι) :
    (piSubgroupEquiv C' C hC x i : G i) = (x : ∀ i, G i) i :=
  rfl

/-- The inverse of `piSubgroupEquiv` as a family in `∏ G_i`. -/
@[simp]
theorem piSubgroupEquiv_symm_apply_coe (y : ∀ i, C' i) :
    ((piSubgroupEquiv C' C hC).symm y : ∀ i, G i) = fun i => (y i : G i) :=
  rfl

/-- `C` is closed when the `C'_i` are. -/
theorem isClosed_of_forall_mem_iff (hC' : ∀ i, IsClosed (C' i : Set (G i))) :
    IsClosed (C : Set (∀ i, G i)) := by
  have h : (C : Set (∀ i, G i)) = Set.pi Set.univ fun i => (C' i : Set (G i)) := by
    ext x
    simp only [SetLike.mem_coe, hC x, Set.mem_pi, Set.mem_univ, true_implies]
  rw [h]
  exact isClosed_set_pi fun i _ => hC' i

end Equivalences

section Measures

variable {ι : Type w} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (C' : ∀ i, Subgroup (G i)) (C : Subgroup (∀ i, G i)) (hC : ∀ x, x ∈ C ↔ ∀ i, x i ∈ C' i)
  (hC' : ∀ i, IsClosed (C' i : Set (G i)))

include hC hC'

/-- For right-invariant Haar measures `μC'_i` on the `C'_i`, the product measure transported to
`C` is a right-invariant Haar measure whose image in `∏ G_i` is the product of the images. -/
theorem exists_piSubgroupMeasure (μC' : ∀ i, Measure (C' i)) [∀ i, (μC' i).IsHaarMeasure]
    [∀ i, (μC' i).IsMulRightInvariant] :
    ∃ M : Measure C, M.IsHaarMeasure ∧ M.IsMulRightInvariant ∧
      M.map Subtype.val = Measure.pi (fun i => (μC' i).map Subtype.val) := by
  let : ∀ i, LocallyCompactSpace (C' i) := fun i => (hC' i).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (C' i) := fun _ =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, SigmaFinite ((μC' i).map (Subtype.val : C' i → G i)) := fun i =>
    (hC' i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  have hCc : IsClosed (C : Set (∀ i, G i)) := isClosed_of_forall_mem_iff C' C hC hC'
  let : LocallyCompactSpace C := hCc.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  let φ := piSubgroupEquiv C' C hC
  let P : Measure (∀ i, C' i) := Measure.pi μC'
  have hφ : Measurable (φ.symm : (∀ i, C' i) → C) := φ.symm.continuous.measurable
  refine ⟨P.map φ.symm, inferInstance, ?_, ?_⟩
  · exact isMulRightInvariant_of_continuousMulEquiv φ P (P.map φ.symm)
  · rw [Measure.map_map measurable_subtype_coe hφ]
    exact Measure.pi_map_pi (fun i => measurable_subtype_coe.aemeasurable)

variable [∀ i, MeasurableSpace (LeftQuotient (C' i))] [∀ i, BorelSpace (LeftQuotient (C' i))]
  [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]

/-- If `ν'_i` is compatible with `(μ_i, μC'_i)`, `ν` with `(∏ μ_i, μC)` and `μC` has the
product image in `∏ G_i`, then `piLeftQuotientHomeomorph` carries `ν` to `∏ ν'_i`. -/
theorem measurePreserving_piLeftQuotientHomeomorph
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (μC' : ∀ i, Measure (C' i)) [∀ i, (μC' i).IsMulRightInvariant]
    [∀ i, IsFiniteMeasureOnCompacts (μC' i)] [∀ i, (μC' i).IsOpenPosMeasure]
    (μC : Measure C) [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC]
    [μC.IsOpenPosMeasure]
    (ν' : ∀ i, Measure (LeftQuotient (C' i))) (ν : Measure (LeftQuotient C))
    (hc' : ∀ i, IsCompatible (C' i) (μ i) (μC' i) (ν' i))
    (hc : IsCompatible C (Measure.pi μ) μC ν)
    (hnormalize : μC.map Subtype.val = Measure.pi (fun i => (μC' i).map Subtype.val)) :
    MeasurePreserving (piLeftQuotientHomeomorph C' C hC) ν (Measure.pi ν') := by
  classical
  let e := piLeftQuotientHomeomorph C' C hC
  have he (x : ∀ i, G i) : e (Quotient.mk _ x) =
      fun i => (Quotient.mk _ (x i) : LeftQuotient (C' i)) := rfl
  have hCc : IsClosed (C : Set (∀ i, G i)) := isClosed_of_forall_mem_iff C' C hC hC'
  let : ∀ i, LocallyCompactSpace (C' i) := fun i => (hC' i).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (C' i) := fun _ =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, SigmaFinite (μC' i) := fun i => inferInstance
  let : ∀ i, SigmaFinite ((μC' i).map (Subtype.val : C' i → G i)) := fun i =>
    (hC' i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  let : ∀ i, T2Space (LeftQuotient (C' i)) := fun i => leftQuotient_t2Space (C' i) (hC' i)
  let : ∀ i, LocallyCompactSpace (LeftQuotient (C' i)) := fun i =>
    leftQuotient_locallyCompactSpace (C' i)
  let : ∀ i, SecondCountableTopology (LeftQuotient (C' i)) := fun i =>
    (leftQuotient_isOpenQuotientMap (C' i)).secondCountableTopology
  let : ∀ i, (ν' i).Regular := fun i => (hc' i).regular
  let : ∀ i, SigmaFinite (ν' i) := fun i => inferInstance
  let : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  let : ν.Regular := hc.regular
  let : (ν.map e).Regular := Measure.Regular.map e
  have hν : ν.map e = Measure.pi ν' := by
    apply eq_pi_of_tensor_integrals_eq
    intro φ
    choose g hg _hpos using fun i =>
      exists_positiveLifting_of_isMulRightInvariant (C' i) (hC' i) (μC' i) (φ i)
    have havg (q : LeftQuotient C) :
        quotientAverageReal C μC (compactPiProduct g) q = compactPiProduct φ (e q) := by
      induction q using Quotient.inductionOn with
      | h x =>
        rw [quotientAverageReal_mk, he]
        change (∫ c : C, ∏ i, g i (c.val i * x i) ∂μC) = ∏ i, φ i (Quotient.mk _ (x i))
        calc
          _ = ∫ a : (∀ i, G i), ∏ i, g i (a i * x i) ∂μC.map Subtype.val := by
            symm
            exact hCc.isClosedEmbedding_subtypeVal.integral_map _
          _ = ∏ i, ∫ a : G i, g i (a * x i) ∂(μC' i).map Subtype.val := by
            rw [hnormalize]
            exact integral_fintype_prod_eq_prod (fun i a => g i (a * x i))
          _ = _ := Finset.prod_congr rfl fun i _ =>
            ((hC' i).isClosedEmbedding_subtypeVal.integral_map (fun a => g i (a * x i))).trans
              (hg i (x i))
    calc
      _ = ∫ q, compactPiProduct φ (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv _
      _ = ∫ q, quotientAverageReal C μC (compactPiProduct g) q ∂ν :=
        integral_congr_ae (ae_of_all _ fun q => (havg q).symm)
      _ = ∫ x, compactPiProduct g x ∂Measure.pi μ :=
        hc.integral_quotientAverageReal _ (compactPiProduct g).continuous
          (compactPiProduct g).hasCompactSupport
      _ = ∏ i, ∫ x, g i x ∂μ i := integral_fintype_prod_eq_prod (fun i => g i)
      _ = ∏ i, ∫ q, φ i q ∂ν' i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← (hc' i).integral_quotientAverageReal
          (g i : G i → ℝ) (g i).continuous (g i).hasCompactSupport]
        apply integral_congr_ae
        refine ae_of_all _ fun q => ?_
        induction q using Quotient.inductionOn with
        | h x => exact hg i x
      _ = _ := (integral_fintype_prod_eq_prod (fun i => φ i)).symm
  exact ⟨e.continuous.measurable, hν⟩

/-- Given right-invariant Haar measures `μ_i` on the `G_i` and `μC'_i` on the `C'_i`, and quotient
measures `ν'_i` compatible with `(μ_i, μC'_i)`, there are a right-invariant Haar measure `μC` on
`C` whose image in `∏ G_i` is the product of the images of the `μC'_i`, and a quotient measure
`ν` compatible with `(∏ μ_i, μC)` that `piLeftQuotientHomeomorph` carries to `∏ ν'_i`. -/
theorem exists_compatible_piLeftQuotient
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (μC' : ∀ i, Measure (C' i)) (hμC'1 : ∀ i, (μC' i).IsHaarMeasure)
    (hμC'2 : ∀ i, (μC' i).IsMulRightInvariant) (ν' : ∀ i, Measure (LeftQuotient (C' i)))
    (hc' : ∀ i, IsCompatible (C' i) (μ i) (μC' i) (ν' i)) :
    ∃ (μC : Measure C) (_ : μC.IsHaarMeasure) (_ : μC.IsMulRightInvariant),
      μC.map Subtype.val = Measure.pi (fun i => (μC' i).map Subtype.val) ∧
      ∃ ν : Measure (LeftQuotient C), IsCompatible C (Measure.pi μ) μC ν ∧
        MeasurePreserving (piLeftQuotientHomeomorph C' C hC) ν (Measure.pi ν') := by
  have := hμC'1
  have := hμC'2
  obtain ⟨μC, h1, h2, h3⟩ := exists_piSubgroupMeasure C' C hC hC' μC'
  have := h1
  have := h2
  have hCc : IsClosed (C : Set (∀ i, G i)) := isClosed_of_forall_mem_iff C' C hC hC'
  let : LocallyCompactSpace C := hCc.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  let : (Measure.pi μ).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hCc (Measure.pi μ) μC
  exact ⟨μC, h1, h2, h3, ν, hν,
    measurePreserving_piLeftQuotientHomeomorph C' C hC hC' μ μC' μC ν' ν hc' hν h3⟩

end Measures

end Langlands.TraceFormula
