import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy
import Langlands.TraceFormula.AdelicRegularCentralizerCompact
import Langlands.TraceFormula.CompactCentralizerMeasures

/-! # Rational and measure comparisons for the ordinary trace terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.BaseChange

namespace Langlands.TraceFormula

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

section Rational

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

/-- The rational point group identified with its diagonal image in the norm-one group. -/
def rationalNormOneEquiv : RationalGroupPoints F G ≃* rationalNormOneSubgroup F G :=
  MonoidHom.ofInjective (rationalNormOne_injective F G)

@[simp] theorem coe_rationalNormOneEquiv (r : RationalGroupPoints F G) :
    (rationalNormOneEquiv F G r : normOneSubgroup F G) = rationalNormOne F G r := rfl

/-- Conjugacy of the rational points is equivalent to conjugacy of their diagonal images
by an element of the rational image. -/
theorem rationalNormOne_conjugate_iff (r s : RationalGroupPoints F G) :
    IsTwistedConjugate (rationalNormOneSubgroup F G) (MonoidHom.id (normOneSubgroup F G))
      (rationalNormOne F G r) (rationalNormOne F G s) ↔
      ∃ z : RationalGroupPoints F G, z⁻¹ * r * z = s := by
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, h⟩
    refine ⟨z, rationalNormOne_injective F G ?_⟩
    simpa only [map_mul, map_inv, MonoidHom.id_apply] using h
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, by simp only [map_mul, map_inv, MonoidHom.id_apply]⟩

end Rational

section GeneralLinear

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

/-- The rational centralizer quotient of an elliptic regular rational matrix
is compact in the actual group-scheme norm-one model. -/
theorem compactSpace_regularEllipticRationalCentralizer
    (r : RationalGroupPoints F GLₙ)
    (h : IsRegularElliptic (GeneralLinearGroupPoints.rationalEquiv F n r)) :
    CompactSpace (LeftQuotient ((rationalNormOneSubgroup F GLₙ).subgroupOf
      (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) (rationalNormOne F GLₙ r)))) := by
  let H := normOneSubgroup F GLₙ
  let Γ := rationalNormOneSubgroup F GLₙ
  let e := GeneralLinearGroupPoints.normOneAdelicHomeomorph F n
  let rat := GeneralLinearGroupPoints.rationalEquiv F n
  let q := rationalNormOne F GLₙ r
  have he (s : RationalGroupPoints F GLₙ) :
      e (rationalNormOne F GLₙ s) = adelicDeterminantNormOnePoint F n (rat s) :=
    Subtype.ext (GeneralLinearGroupPoints.adelicHomeomorph_rational F n s)
  let Γ' := adelicDeterminantNormOneRational F n
  have hΓ (x : H) : e x ∈ Γ' ↔ x ∈ Γ := by
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨z, hz⟩ := rat.surjective s
      refine ⟨z, e.injective ?_⟩
      rw [he, hz]
      exact Subtype.ext hs
    · rintro ⟨s, rfl⟩
      exact ⟨rat s, (congrArg Subtype.val (he s)).symm⟩
  let C := twistedCentralizer (MonoidHom.id H) q
  let C' := twistedCentralizer (MonoidHom.id (AdelicGL.determinantNormOne F n)) (e q)
  let eC : C ≃ₜ* C' := subgroupContinuousMulEquiv e C C' (fun x => by
    change (e x)⁻¹ * e q * e x = e q ↔ x⁻¹ * q * x = q
    rw [← map_inv, ← map_mul, ← map_mul, e.injective.eq_iff])
  let eQ : LeftQuotient (Γ.subgroupOf C) ≃ₜ LeftQuotient (Γ'.subgroupOf C') :=
    Homeomorph.Quotient.congr eC.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y.val * x.val⁻¹ ∈ Γ ↔ e y.val * (e x.val)⁻¹ ∈ Γ'
      rw [← map_inv, ← map_mul]
      exact (hΓ _).symm)
  let : CompactSpace (LeftQuotient (Γ'.subgroupOf C')) := by
    change IsCompactTwistedCentralizerQuotient Γ' (ContinuousMulEquiv.refl _) (e q)
    rw [he r]
    exact adelicRegularCentralizerCompactQuotient F n (rat r) h.2 h.1
  exact eQ.symm.compactSpace

end GeneralLinear

section Terms

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [DiscreteTopology Γ]
  {μH : Measure H} [μH.IsMulLeftInvariant] {q r : H}

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The ordinary weighted orbital term is constant on rational conjugacy classes,
for any compatible measure choices at the two representatives. -/
theorem TwistedGeometricMeasures.term_eq_of_rationalConjugate
    (d : TwistedGeometricMeasures Γ (MonoidHom.id H) q μH)
    (e : TwistedGeometricMeasures Γ (MonoidHom.id H) r μH)
    (h : IsTwistedConjugate Γ (MonoidHom.id H) q r) (f : H → ℂ) :
    d.term f = e.term f := by
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  let := e.rightInvariant
  let := e.finiteOnCompacts
  let := e.openPos
  exact (orbitalTerm_eq_of_isConjugate Γ h μH d.centralizer d.orbital_compatible
    d.rational_compatible e.centralizer e.orbital_compatible e.rational_compatible).2.2 f

omit [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [DiscreteTopology Γ]
  [μH.IsMulLeftInvariant] in
/-- A nonzero term has a nonzero value of the test on an adelic conjugate. -/
theorem TwistedGeometricMeasures.exists_orbit_ne_zero_of_term_ne_zero
    (d : TwistedGeometricMeasures Γ (MonoidHom.id H) q μH) (f : H → ℂ)
    (h : d.term f ≠ 0) : ∃ x : H, f (x⁻¹ * q * x) ≠ 0 := by
  by_contra! hzero
  have horbit := twistedOrbitFunction_eq_zero (MonoidHom.id H) q hzero
  exact h (by simp [TwistedGeometricMeasures.term, twistedOrbitalIntegral, horbit])

end Terms

/-- Two finite sums are equal if their nonzero summands match by injective keys
in both directions. -/
theorem sum_eq_of_nonzero_matches {m n : ℕ} {K : Type*}
    {p : Fin m → K} {q : Fin n → K} (hp : Function.Injective p) (hq : Function.Injective q)
    (a : Fin m → ℂ) (b : Fin n → ℂ)
    (hab : ∀ i, a i ≠ 0 → ∃ j, p i = q j ∧ a i = b j)
    (hba : ∀ j, b j ≠ 0 → ∃ i, p i = q j ∧ a i = b j) :
    ∑ i, a i = ∑ j, b j := by
  classical
  choose k hk using hab
  refine Finset.sum_bij_ne_zero (fun i _ hi => k i hi)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ hi i' _ hi' he
    exact hp ((hk i hi).1.trans (he ▸ (hk i' hi').1.symm))
  · intro j _ hj
    obtain ⟨i, hpi, habi⟩ := hba j hj
    have hi : a i ≠ 0 := habi ▸ hj
    exact ⟨i, Finset.mem_univ _, hi, hq ((hk i hi).1.symm.trans hpi)⟩
  · intro i _ hi
    exact (hk i hi).2

end Langlands.TraceFormula
