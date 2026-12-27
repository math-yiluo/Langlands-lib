import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalRegular
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Compatibility of diagonal Haar normalizations for SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)

local notation "M" => (diagonal F ⧸ π.central ⊥)

private theorem out_mk_bot (x : diagonal F) :
    (QuotientGroup.mk x : M).out = x := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (π.central ⊥) x
  have h : c.val = 1 := by
    obtain ⟨u, hu, he⟩ := c.property
    change π.embedUnits u = c.val at he
    rw [← he, Subgroup.mem_bot.mp hu, map_one]
  rw [hc, h, mul_one]

/-- The canonical quotient map for trivial central datum, as a topological group isomorphism. -/
def trivialQuotient : diagonal F ≃ₜ* M where
  toFun := QuotientGroup.mk
  invFun := Quotient.out
  left_inv := π.out_mk_bot
  right_inv := QuotientGroup.out_eq'
  map_mul' := QuotientGroup.mk_mul _
  continuous_toFun := QuotientGroup.continuous_mk
  continuous_invFun := by
    rw [(QuotientGroup.isQuotientMap_mk (π.central ⊥)).continuous_iff]
    simp only [Function.comp_def, π.out_mk_bot]
    exact continuous_id

theorem norm_point_eq_one (n : ℤ) (u : normOne F) :
    ‖(π.point n u).val.val 0 0‖ = 1 ↔ n = 0 := by
  change ‖(↑(π.val ^ n * u.val) : F)‖ = 1 ↔ n = 0
  constructor
  · intro h
    have he := π.ord_normOne ⟨π.val ^ n * u.val, h⟩
    change π.ord (π.val ^ n * u.val) = 0 at he
    rwa [π.ord_mul, π.ord_zpow, π.ord_normOne, add_zero] at he
  · rintro rfl
    rw [zpow_zero, one_mul]
    exact u.property

theorem norm_set_eq :
    {t : diagonal F | ‖t.val.val 0 0‖ = 1} = Set.range π.embedUnits := by
  ext t
  obtain ⟨n, u, rfl⟩ := π.point_surjective t
  change ‖(π.point n u).val.val 0 0‖ = 1 ↔ ∃ v, π.point 0 v = π.point n u
  rw [π.norm_point_eq_one]
  constructor
  · rintro rfl
    exact ⟨u, rfl⟩
  · rintro ⟨v, h⟩
    exact congrArg Multiplicative.toAdd (Prod.mk.inj (π.diagonalSplit.injective h)).1.symm

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [MeasurableSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [BorelSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [MeasurableSpace (diagonal F ⧸ π.central ⊥)] [BorelSpace (diagonal F ⧸ π.central ⊥)]
  (μ : Measure (normOne F ⧸ (⊥ : Subgroup (normOne F)))) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- Counting measure on the order lattice with compact slices of mass one, on the torus itself. -/
def torusHaar : Measure (diagonal F) :=
  (π.diagonalMeasure ⊥ μ).map π.trivialQuotient.symm

instance : (π.torusHaar μ).IsHaarMeasure := by
  unfold torusHaar
  infer_instance

omit [μ.IsMulLeftInvariant] [LocallyCompactSpace F] in
theorem torusHaar_norm : π.torusHaar μ {t | ‖t.val.val 0 0‖ = 1} = 1 := by
  have hset : π.trivialQuotient.symm ⁻¹' {t | ‖t.val.val 0 0‖ = 1} =
      π.classOrder ⊥ ⁻¹' {0} := by
    ext x
    obtain ⟨y, rfl⟩ := π.trivialQuotient.surjective x
    obtain ⟨n, u, rfl⟩ := π.point_surjective y
    rw [Set.mem_preimage, ContinuousMulEquiv.symm_apply_apply, Set.mem_ofPred_eq,
      π.norm_point_eq_one]
    change n = 0 ↔ π.classOrder ⊥ (QuotientGroup.mk (π.point n u)) = 0
    rw [π.classOrder_mk, point, ContinuousMulEquiv.symm_apply_apply]
    exact ⟨fun hn => funext (fun _ => hn), fun hn => congrFun hn ()⟩
  have hm : MeasurableSet {t : diagonal F | ‖t.val.val 0 0‖ = 1} := by
    rw [π.norm_set_eq]
    exact π.isOpen_embedUnits.measurableSet
  have hi : Measurable π.trivialQuotient.symm := π.trivialQuotient.symm.continuous.measurable
  rw [torusHaar, Measure.map_apply hi hm,
    hset, π.measure_order_fibre]

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

theorem torusHaar_eq (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) : π.torusHaar μ = dt := by
  let K : TopologicalSpace.PositiveCompacts (diagonal F) :=
    ⟨⟨Set.range π.embedUnits, isCompact_range π.embedUnits.continuous⟩,
      by rw [π.isOpen_embedUnits.interior_eq]; exact Set.range_nonempty _⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have hμ := π.torusHaar_norm μ
  rw [π.norm_set_eq] at ht hμ
  exact ((Measure.haarMeasure_eq_iff K _).mpr hμ).symm.trans
    ((Measure.haarMeasure_eq_iff K _).mpr ht)

theorem measurePreserving_trivialQuotient (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) :
    MeasurePreserving π.trivialQuotient dt (π.diagonalMeasure ⊥ μ) := by
  have hi : Measurable π.trivialQuotient.symm := π.trivialQuotient.symm.continuous.measurable
  have hj : Measurable π.trivialQuotient := π.trivialQuotient.continuous.measurable
  refine ⟨hj, ?_⟩
  rw [← π.torusHaar_eq μ dt ht, torusHaar, Measure.map_map hj hi]
  simp [Function.comp_def]

variable {ζ : π.central ⊥ →* Circle} (f g : π.Schwartz ζ)

include μ in
theorem integrable_pair (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) :
    Integrable (fun x => f x * conj (g x)) dt := by
  have hi := (π.measurePreserving_trivialQuotient μ dt ht).integrable_comp_of_integrable
    (π.orbital_integral f g μ).1
  change Integrable (fun x => π.orbital f g (QuotientGroup.mk x)) dt at hi
  simpa only [π.orbital_mk] using hi

variable [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]

theorem distribution_regular (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) :
    π.distribution f g μ = ∫ x in regularDiagonal F, f x * conj (g x) ∂dt := by
  have he := π.measurePreserving_trivialQuotient μ dt ht
  rw [π.distribution_eq, ← he.map_eq, integral_map he.measurable.aemeasurable
      (π.orbital f g).continuous.aestronglyMeasurable, restrict_regularDiagonal]
  simp only [show (π.trivialQuotient : diagonal F → M) = QuotientGroup.mk from rfl, π.orbital_mk]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
