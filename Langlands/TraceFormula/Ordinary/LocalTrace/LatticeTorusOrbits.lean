import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeCentralTrace
import Langlands.TraceFormula.Ordinary.LocalTrace.RGroupFactor

/-! Spectral measure for a free lattice factor with compact character labels. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate Classical ENNReal

universe u v

namespace Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorus

section Orbits

variable (T : Type u) (J : Type v)

/-- The dual torus acts freely and transitively on the second factor. -/
def orbits : DiscreteOrbits.{max u v,v,u} (T × (J → Circle)) (Additive (J → Circle)) where
  Orbit := T
  base τ := (τ, 1)
  twist z p := (p.1, z.toMul * p.2)
  RGroup _ := ULift.{u} Unit
  r _ := 1
  stabilizer _ := ⊥

theorem twist_base (τ : T) (z : Additive (J → Circle)) :
    (orbits T J).twist z ((orbits T J).base τ) = (τ, z.toMul) := by
  change (τ, z.toMul * 1) = _
  rw [mul_one]

theorem twist_fixes_iff (p : T × (J → Circle)) (z : Additive (J → Circle)) :
    (orbits T J).twist z p = p ↔ z = 0 := by
  change (p.1, z.toMul * p.2) = (p.1, p.2) ↔ z.toMul = 1
  rw [Prod.mk.injEq, and_iff_right rfl, mul_eq_right]

theorem twist_add (z w : Additive (J → Circle)) (p : T × (J → Circle)) :
    (orbits T J).twist (z + w) p = (orbits T J).twist z ((orbits T J).twist w p) := by
  change (p.1, z.toMul * w.toMul * p.2) = (p.1, z.toMul * (w.toMul * p.2))
  rw [mul_assoc]

theorem twist_base_bijective :
    Function.Bijective (fun p : T × Additive (J → Circle) =>
      (orbits T J).twist p.2 ((orbits T J).base p.1)) := by
  simp only [twist_base]
  exact Function.bijective_id

theorem weight_one (τ : (orbits T J).Orbit) : (orbits T J).weight τ = 1 := by
  have h₁ : Subsingleton ((orbits T J).RGroup τ) :=
    inferInstanceAs (Subsingleton (ULift.{u} Unit))
  have h₂ : Nat.card (Subgroup.centralizer {(orbits T J).r τ}) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have h₃ : Nat.card ((orbits T J).stabilizer τ) = 1 :=
    AddSubgroup.card_bot
  rw [DiscreteOrbits.weight, h₂, h₃]
  simp

/-- Use the same measurable sets on the additive copy of the twisting torus. -/
abbrev twistMeasurableSpace : MeasurableSpace (Additive (J → Circle)) :=
  inferInstanceAs (MeasurableSpace (J → Circle))

attribute [local instance] twistMeasurableSpace

variable {J} [MeasurableSpace (T × (J → Circle))] (ν : Measure (J → Circle))

/-- Integration over the dual torus in each orbit with the discrete orbit weights. -/
def orbitMeasure : Measure (T × (J → Circle)) := (orbits T J).measure ν

theorem orbitMeasure_eq : orbitMeasure T ν = Measure.sum fun τ : T => ν.map (Prod.mk τ) := by
  unfold orbitMeasure DiscreteOrbits.measure
  congr 1
  funext τ
  rw [weight_one, one_smul]
  change ν.map (fun z => ((show T from τ), z * 1)) = ν.map (Prod.mk (show T from τ))
  simp only [mul_one]

variable {T} [TopologicalSpace T] [Fintype J]
  [BorelSpace (T × (J → Circle))]

theorem integrate_orbits (φ : T × (J → Circle) → ℂ) (hc : Continuous φ)
    (hi : ∀ τ, Integrable (fun z => φ (τ, z)) ν)
    (hs : Summable fun τ => ∫ z, ‖φ (τ, z)‖ ∂ν) :
    Integrable φ (orbitMeasure T ν) ∧
    HasSum (fun τ => ∫ z, φ (τ, z) ∂ν) (∫ p, φ p ∂orbitMeasure T ν) := by
  have hm (τ : T) : Measurable (Prod.mk τ : (J → Circle) → T × (J → Circle)) :=
    (continuous_const.prodMk continuous_id).measurable
  rw [orbitMeasure_eq]
  have h : Integrable φ (Measure.sum fun τ : T => ν.map (Prod.mk τ)) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    convert! hs.tsum_ofReal_lt_top with τ
    rw [lintegral_map hc.measurable.enorm (hm τ), ofReal_integral_eq_lintegral_ofReal (hi τ).norm]
    · simp_rw [ofReal_norm]
    · exact ae_of_all _ fun _ => norm_nonneg _
  refine ⟨h, ?_⟩
  exact (hasSum_integral_measure h).congr_fun fun τ =>
    (integral_map (hm τ).aemeasurable hc.aestronglyMeasurable).symm

end Orbits

open CompactTorus LatticeFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {J : Type*} [Fintype J] {Z : Subgroup G} {ζ : Z →* Circle}
  (f g : Test J Z ζ) [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z)) [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] in
theorem continuous_density : Continuous (Function.uncurry (density f g μ)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro τ
  exact (continuous_transform f μ τ).mul (Complex.continuous_conj.comp (continuous_transform g μ τ))

variable [BorelSpace (G ⧸ Z)] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]
  [MeasurableSpace (CompactTorus.Param Z ζ × (J → Circle))]
  [BorelSpace (CompactTorus.Param Z ζ × (J → Circle))]
  (ν : Measure (J → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem integral_density (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    Integrable (Function.uncurry (density f g μ)) (orbitMeasure (CompactTorus.Param Z ζ) ν) ∧
    (∫ p, density f g μ p.1 p.2 ∂orbitMeasure (CompactTorus.Param Z ζ) ν) = geometric f g μ := by
  have hi (τ : CompactTorus.Param Z ζ) : Integrable (density f g μ τ) ν :=
    ((continuous_transform f μ τ).mul
      (Complex.continuous_conj.comp (continuous_transform g μ τ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h := integrate_orbits ν (Function.uncurry (density f g μ)) (continuous_density f g μ) hi
    (summable_integral_norm_density f g μ ν hZ hζ)
  exact ⟨h.1, h.2.unique (hasSum_integral_density f g μ ν hZ hζ)⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorus
