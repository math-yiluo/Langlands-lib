import Langlands.TraceFormula.AbstractSimpleTwistedStatement
import Mathlib.Analysis.Complex.Circle

/-!
# The abstract simple trace formula weighted by a character

Statement only (no proof). For a unimodular locally compact group `G`, a discrete subgroup
`Γ`, a continuous unitary character `ω` of `G` trivial on `Γ` and a compactly supported
continuous `f`, let `M_ω` be multiplication by `ω` on `L²(Γ \ G)`. Suppose that
`R(f) ∘ M_ω` is trace class, that every `x` with `f (x⁻¹ γ x) ≠ 0` for some `γ ∈ Γ` lies in
`Γ · C` for one compact set `C`, that the `Γ`-conjugacy classes of `Γ` meeting the
`G`-conjugates of the support of `f` are finitely many, with representatives `r i`, and that
each `(Γ ∩ C_{r i}) \ C_{r i}` has finite volume and each orbital integral of `|f|` converges.
Then

`tr (R(f) ∘ M_ω) = ∑_{i : ω = 1 on C_{r i}} vol((Γ ∩ C_{r i}) \ C_{r i}) · ∫_{C_{r i} \ G} ω(x) f(x⁻¹ r_i x) dx`.

Getz–Hahn 2024, Theorem 18.2.5 for the diagonal subgroup and a character, with Lemma 17.8.5;
Henniart–Herb 1995, Lemma 7.3 for `GL_n` and the character `κ ∘ det`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory
open Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

universe uG

section Weighted

variable {G : Type uG} [Group G]

/-- The weighted orbit integrand `x ↦ ω(x) f(x⁻¹ δ x)`, descended to the left coset space
`C_δ \ G` of the centralizer `C_δ` of `δ`. It is defined when `ω` is trivial on `C_δ`, which
is the hypothesis `hω`. -/
def weightedOrbitFunction (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ) :
    LeftQuotient (twistedCentralizer (MonoidHom.id G) δ) → ℂ :=
  descend (twistedCentralizer (MonoidHom.id G) δ)
    (fun x => (ω x : ℂ) * f (x⁻¹ * δ * x)) (fun c x => by
      have hc : ω c.val = 1 := hω c.val c.property
      have hconj := twistedConj_left_mul (MonoidHom.id G) δ c x
      simp only [MonoidHom.id_apply] at hconj
      simp only [map_mul, hc, one_mul, hconj])

@[simp] theorem weightedOrbitFunction_mk (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ) (x : G) :
    weightedOrbitFunction ω δ hω f (Quotient.mk _ x) = (ω x : ℂ) * f (x⁻¹ * δ * x) := rfl

/-- The orbital integral of `f` at `δ` weighted by `ω`, `∫_{C_δ \ G} ω(x) f(x⁻¹ δ x) dν(x)`,
for a character `ω` trivial on the centralizer `C_δ` and a supplied measure `ν` on `C_δ \ G`.
It is Mathlib's Bochner integral, equal to zero if the integrand is not `ν`-integrable. -/
def weightedOrbitalIntegral (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ) : ℂ :=
  ∫ q, weightedOrbitFunction ω δ hω f q ∂ν

end Weighted

open Classical in
/-- **The abstract simple trace formula weighted by a character.** Under the hypotheses
listed in the module docstring, the trace of `R(f) ∘ M_ω` on `L²(Γ \ G, ν)`, where `M_ω` is
multiplication by the unitary character `ω` trivial on `Γ`, is the finite sum, over the
representatives `r i` of the relevant `Γ`-conjugacy classes such that `ω` is trivial on the
centralizer `C_{r i}`, of `vol((Γ ∩ C_{r i}) \ C_{r i})` times the orbital integral of `f` at
`r i` weighted by `ω`. The classes on whose centralizer `ω` is not trivial contribute zero. -/
def AbstractSimpleWeightedTraceFormulaStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (ν : Measure (LeftQuotient Γ)), IsCompatible Γ μG Measure.count ν →
    ∀ (ω : G →* Circle), Continuous ω → (∀ γ ∈ Γ, ω γ = 1) →
    ∀ (ωΓ : LeftQuotient Γ → ℂ), (∀ x : G, ωΓ (Quotient.mk _ x) = (ω x : ℂ)) →
    ∀ (M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
    (∀ φ : Lp ℂ 2 ν, (M φ : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => ωΓ q * φ q) →
    ∀ (π : G →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
      (hπnorm : ∀ (g : G) (φ : Lp ℂ 2 ν), ‖π g φ‖ = ‖φ‖)
      (hπmeas : ∀ φ : Lp ℂ 2 ν, AEStronglyMeasurable (fun g => π g φ) μG),
    (∀ (g : G) (φ : Lp ℂ 2 ν),
      (π g φ : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => φ (rightTranslate Γ g q)) →
    ∀ f : C_c(G, ℂ),
    IsTraceClass ((Langlands.Analysis.integratedIsometricAction μG π hπnorm hπmeas f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).comp M) →
    (∃ C : Set G, IsCompact C ∧
      ∀ x : G, ∀ γ ∈ Γ, f (x⁻¹ * γ * x) ≠ 0 → ∃ g ∈ Γ, ∃ y ∈ C, x = g * y) →
    ∀ (n : ℕ) (r : Fin n → Γ),
    (∀ i j, IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) (r j : G) → i = j) →
    (∀ γ ∈ Γ, (∃ x : G, f (x⁻¹ * γ * x) ≠ 0) →
      ∃ i, IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) γ) →
    ∀ [∀ i, MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r i : G)))]
      [∀ i, BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r i : G)))]
      [∀ i, MeasurableSpace
        (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) (r i : G))))]
      [∀ i, BorelSpace
        (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) (r i : G))))]
      (μC : ∀ i, Measure (twistedCentralizer (MonoidHom.id G) (r i : G)))
      [∀ i, (μC i).IsMulRightInvariant] [∀ i, IsFiniteMeasureOnCompacts (μC i)]
      [∀ i, (μC i).IsOpenPosMeasure]
      (νC : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r i : G))))
      (νΓC : ∀ i, Measure
        (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) (r i : G))))),
    (∀ i, IsCompatible (twistedCentralizer (MonoidHom.id G) (r i : G)) μG (μC i) (νC i)) →
    (∀ i, IsCompatible (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) (r i : G))) (μC i)
      Measure.count (νΓC i)) →
    (∀ i, νΓC i Set.univ ≠ ⊤) →
    (∀ i, Integrable (twistedOrbitFunction (MonoidHom.id G) (r i : G) f) (νC i)) →
    operatorTrace ((Langlands.Analysis.integratedIsometricAction μG π hπnorm hπmeas f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).comp M) =
      ∑ i, if hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (r i : G), ω c = 1 then
          ((νΓC i Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω (r i : G) hω (νC i) f
        else 0

end Langlands.TraceFormula
