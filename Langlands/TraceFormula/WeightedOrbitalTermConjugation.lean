import Langlands.TraceFormula.WeightedOrbitalFullFactor
import Langlands.TraceFormula.TwistedOrbitalTermInvariance
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-!
# Invariance of a weighted orbital term under rational conjugation

Let `δ' = y⁻¹ δ y` for an element `y` of the discrete rational subgroup. Assume `ω y = 1`
and that `ω` is trivial on the centralizer of `δ`, hence also on the centralizer of `δ'`.
For compatible measures at the two elements over the same ambient measure, the product of
the rational covolume and the weighted orbital integral agrees at `δ` and `δ'`.
-/

noncomputable section

universe u

open MeasureTheory Langlands.QuotientIntegration Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem weightedOrbitalTerm_eq_of_rationalConj
    (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (ω : G →* Circle) {δ δ' y : G} (hy : y ∈ Γ) (hyω : ω y = 1)
    (hconj : y⁻¹ * δ * y = δ')
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ', ω c = 1)
    (d : TwistedGeometricMeasures Γ (MonoidHom.id G) δ μ)
    (d' : TwistedGeometricMeasures Γ (MonoidHom.id G) δ' μ) (f : G → ℂ) :
    ((d.rational Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω δ hω d.orbital f =
      ((d'.rational Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω δ' hω' d'.orbital f := by
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  let := d'.rightInvariant
  let := d'.finiteOnCompacts
  let := d'.openPos
  have hr : IsTwistedConjugate Γ (MonoidHom.id G) δ δ' := ⟨y, hy, hconj⟩
  have hw :
      orbitalIntegral δ' d'.orbital (orbitWeight ω δ f) =
        orbitalIntegral δ' d'.orbital (orbitWeight ω δ' f) := by
    apply orbitalIntegral_congr_conj
    intro x
    have h : (y * x)⁻¹ * δ * (y * x) = x⁻¹ * δ' * x := by rw [← hconj]; group
    rw [← h, orbitWeight_conj ω δ hω, h, orbitWeight_conj ω δ' hω', map_mul, hyω, one_mul]
  rw [weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight,
    weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight, ← hw]
  exact (orbitalTerm_eq_of_isConjugate Γ hr μ d.centralizer d.orbital_compatible
    d.rational_compatible d'.centralizer d'.orbital_compatible d'.rational_compatible).2.2 _

end Langlands.TraceFormula
