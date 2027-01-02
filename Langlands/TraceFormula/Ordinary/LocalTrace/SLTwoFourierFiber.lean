import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoOrbitalFourier

/-! # Split orbital Fourier expansion at a fixed central character -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory

namespace Langlands.TraceFormula.Ordinary.LocalTrace

namespace LatticeTorus

variable {T J : Type*} [TopologicalSpace T] [Fintype J] (c : T → Prop)
  [MeasurableSpace (T × (J → Circle))] [BorelSpace (T × (J → Circle))]
  [MeasurableSpace (Subtype c × (J → Circle))] [BorelSpace (Subtype c × (J → Circle))]
  (ν : Measure (J → Circle))

/-- Restrict the orbit labels of an absolutely convergent integral to a family
containing all the labels on which the integrand is nonzero. -/
theorem integral_orbitMeasure_subtype {φ : T × (J → Circle) → ℂ}
    (hi : Integrable φ (orbitMeasure T ν)) (hs : ∀ p, φ p ≠ 0 → c p.1) :
    Integrable (fun p => φ (p.1.val, p.2)) (orbitMeasure (Subtype c) ν) ∧
      (∫ p, φ (p.1.val, p.2) ∂orbitMeasure (Subtype c) ν) = ∫ p, φ p ∂orbitMeasure T ν := by
  let j : Subtype c × (J → Circle) → T × (J → Circle) := fun p => (p.1.val, p.2)
  have hj : Measurable j := (continuous_fst.subtype_val.prodMk continuous_snd).measurable
  have hm (τ : Subtype c) : Measurable (Prod.mk τ : (J → Circle) → _) :=
    (continuous_const.prodMk continuous_id).measurable
  have he : (orbitMeasure (Subtype c) ν).map j =
      Measure.sum fun τ : Subtype c => ν.map (Prod.mk τ.val) := by
    rw [orbitMeasure_eq, Measure.map_sum hj.aemeasurable]
    congr 1
    funext τ
    rw [Measure.map_map hj (hm τ)]
    rfl
  have hl : (orbitMeasure (Subtype c) ν).map j ≤ orbitMeasure T ν := by
    rw [he, orbitMeasure_eq]
    refine Measure.le_iff.mpr fun s h => ?_
    rw [Measure.sum_apply _ h, Measure.sum_apply _ h]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun τ : T => ν.map (Prod.mk τ) s)
  have hsub := hi.mono_measure hl
  refine ⟨hsub.comp_measurable hj, ?_⟩
  change (∫ p, φ (j p) ∂orbitMeasure (Subtype c) ν) = _
  rw [← integral_map hj.aemeasurable hsub.aestronglyMeasurable]
  rw [he] at hsub ⊢
  rw [orbitMeasure_eq] at hi ⊢
  rw [integral_sum_measure hsub, integral_sum_measure hi]
  refine tsum_subtype_eq_of_support_subset (s := {τ | c τ})
    (f := fun τ : T => ∫ x, φ x ∂ν.map (Prod.mk τ)) ?_
  intro τ hτ
  by_contra hc
  have hm' : Measurable (Prod.mk τ : (J → Circle) → _) :=
    (continuous_const.prodMk continuous_id).measurable
  have ht := hi.mono_measure (Measure.le_sum _ τ)
  apply hτ
  change (∫ x, φ x ∂ν.map (Prod.mk τ)) = 0
  rw [integral_map hm'.aemeasurable ht.aestronglyMeasurable]
  have hzero (z : J → Circle) : φ (τ, z) = 0 := by_contra fun h => hc (hs _ h)
  simp [hzero]

end LatticeTorus

namespace SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (π : Uniformizer F) (ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle)

local notation "G" => SpecialLinearGroup (Fin 2) F

/-- Compact character labels for the split diagonal torus over `ζ`. -/
abbrev SplitParam := {τ : PontryaginDual (normOne F) //
  ∀ z : Subgroup.center G, τ (π.diagonalSplit.symm (centerDiagonal z)).2 = ζ z}

theorem twist_restrictUnits (χ : PontryaginDual (diagonal F)) :
    π.twist (π.restrictUnits χ) (fun _ => (χ (π.point 1 1))⁻¹) = χ := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨n, u, rfl⟩ := π.point_surjective x
  change π.twist (π.restrictUnits χ) (fun _ => (χ (π.point 1 1))⁻¹)
    (π.point n u) = χ (π.point n u)
  rw [π.twist_point, _root_.inv_zpow, inv_inv, π.character_point χ n u]
  rfl

/-- The orbit parametrization counts every continuous unitary diagonal character
with prescribed restriction to the center exactly once. -/
def splitCharacters : π.SplitParam ζ × (Unit → Circle) ≃
    {χ : PontryaginDual (diagonal F) // ∀ z : Subgroup.center G, χ (centerDiagonal z) = ζ z} where
  toFun p := ⟨π.twist p.1.val p.2, fun z => (π.twist_center _ _ z).trans (p.1.property z)⟩
  invFun χ := (⟨π.restrictUnits χ.val, fun z => by
    rw [← π.twist_center _ (fun _ => (χ.val (π.point 1 1))⁻¹), π.twist_restrictUnits]
    exact χ.property z⟩, fun _ => (χ.val (π.point 1 1))⁻¹)
  left_inv := by
    rintro ⟨τ, a⟩
    apply Prod.ext
    · apply Subtype.ext
      apply ContinuousMonoidHom.ext
      intro u
      change π.twist τ.val a (π.point 0 u) = τ.val u
      simp [π.twist_point]
    · funext i
      cases i
      change (π.twist τ.val a (π.point 1 1))⁻¹ = a ()
      simp [π.twist_point]
  right_inv χ := Subtype.ext (π.twist_restrictUnits χ.val)

variable {ζ} [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq)
  [MeasurableSpace (π.SplitParam ζ × (Unit → Circle))]
  [BorelSpace (π.SplitParam ζ × (Unit → Circle))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

local notation "dχ" => LatticeTorus.orbitMeasure (π.SplitParam ζ) ν

include ht hw in
/-- The split contribution uses only the orbit measure on the central fiber. -/
theorem kernelDistribution_fourierFiber (f g : π.SphericalSchwartz ζ) :
    Integrable (fun p => π.splitFourierDensity dq dt f g (p.1.val, p.2)) dχ ∧
    π.kernelDistribution dg (π.sphericalTensor f g) =
      ellipticTerm F dg f g - (1 / 2 : ℂ) *
        ∫ p, π.splitFourierDensity dq dt f g (p.1.val, p.2) ∂dχ := by
  let : MeasurableSpace (PontryaginDual (normOne F) × (Unit → Circle)) := borel _
  have : BorelSpace (PontryaginDual (normOne F) × (Unit → Circle)) := ⟨rfl⟩
  obtain ⟨hi, he⟩ := π.kernelDistribution_fourier dq dt dg ht hw ν f g
  have h := LatticeTorus.integral_orbitMeasure_subtype
    (fun τ : PontryaginDual (normOne F) => ∀ z : Subgroup.center G,
      τ (π.diagonalSplit.symm (centerDiagonal z)).2 = ζ z) ν hi
    (π.splitFourierDensity_center dq dt f g)
  exact ⟨h.1, by rw [h.2, he]⟩

end SLTwo.Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace
