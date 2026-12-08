import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Noncancellation in a finite geometric trace expansion -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory Langlands.QuotientIntegration Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {θ : G →* G} {μG : Measure G}

/-- In a finite geometric expansion, assume all nonzero terms have the same
value. A nonzero geometric term at any covered rational point then makes
the sum nonzero. -/
def GeometricTraceNoncancellationStatement : Prop :=
  ∀ [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [DiscreteTopology Γ] [μG.IsMulLeftInvariant],
  Continuous θ →
  ∀ (f : G → ℂ) (z trace : ℂ) {m : ℕ} (r : Fin m → Γ),
    (∀ q : Γ, (∃ x : G, f (x⁻¹ * q.val * θ x) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ θ (r j).val q.val) →
    (∀ j, Nonempty (TwistedGeometricMeasures Γ θ (r j).val μG)) →
    (∀ d : ∀ j, TwistedGeometricMeasures Γ θ (r j).val μG, trace = ∑ j, (d j).term f) →
    (∀ j (d : TwistedGeometricMeasures Γ θ (r j).val μG), d.term f ≠ 0 → d.term f = z) →
    ∀ q : Γ, ∀ d₀ : TwistedGeometricMeasures Γ θ q.val μG, d₀.term f ≠ 0 → trace ≠ 0

set_option maxHeartbeats 1300000 in
/-- Transport a nonzero term to a representative in the expansion, then
sum over the nonzero terms. -/
theorem geometricTraceNoncancellation :
    GeometricTraceNoncancellationStatement (Γ := Γ) (θ := θ) (μG := μG) := by
  intro _ _ _ _ _ hθ f z trace m r hcover hmeas hsum hconst q d₀ h₀
  classical
  let d (j : Fin m) := (hmeas j).some
  have hOrb : twistedOrbitalIntegral θ q.val d₀.orbital f ≠ 0 := right_ne_zero_of_mul h₀
  obtain ⟨j, hj⟩ := hcover q (exists_twistedOrbit_ne_zero_of_twistedOrbitalIntegral_ne_zero _ f hOrb)
  let _ := d₀.rightInvariant
  let _ := d₀.finiteOnCompacts
  let _ := d₀.openPos
  let _ := (d j).rightInvariant
  let _ := (d j).finiteOnCompacts
  let _ := (d j).openPos
  have hterm : d₀.term f = (d j).term f :=
    (twistedOrbitalTerm_eq_of_isTwistedConjugate Γ θ hθ hj.symm μG d₀.centralizer
      d₀.orbital_compatible d₀.rational_compatible (d j).centralizer
      (d j).orbital_compatible (d j).rational_compatible).2.2 f
  have hjne : (d j).term f ≠ 0 := hterm ▸ h₀
  have hzne : z ≠ 0 := hconst j (d j) hjne ▸ hjne
  let R := Finset.univ.filter fun k : Fin m => (d k).term f ≠ 0
  have hR : R.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩⟩
  have hfilter : (∑ k ∈ R, (d k).term f) = ∑ k, (d k).term f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · exact (not_ne_iff.mp hk).symm
  rw [hsum d, ← hfilter]
  have hEq : (∑ k ∈ R, (d k).term f) = R.card • z :=
    (Finset.sum_congr rfl fun k hk => hconst k (d k) (Finset.mem_filter.mp hk).2).trans
      (Finset.sum_const z)
  rw [hEq, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hR.card_ne_zero) hzne

end Langlands.TraceFormula
