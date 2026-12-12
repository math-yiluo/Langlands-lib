import Langlands.TraceFormula.SplitOrbitalMatching

/-! # The finite orbital product for prescribed quotient measures -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory MeasureTheory.Measure Topology Langlands.QuotientIntegration
open scoped ENNReal NNReal

universe u

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

section Product

variable {m : ℕ}
  {H : Fin m → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {J X : Type u} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (D : (∀ i, H i) × J ≃ₜ* X) (δ : X)

local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

/-- In a finite product decomposition, an ordinary orbital integral of a
product test with a compact open tail equals the product of the local
orbital integrals times a fixed positive scalar. The global Haar and
centralizer measures may be arbitrary compatible normalizations. -/
def SplitOrbitalProductScalarStatement : Prop :=
  have := ‹SecondCountableTopology X›;
  have := ‹LocallyCompactSpace X›;
  have := ‹T2Space X›;
  have := ‹BorelSpace J›;
  have := ‹SecondCountableTopology J›;
  have := ‹LocallyCompactSpace J›;
  have := ‹T2Space J›;
  have := ‹IsTopologicalGroup J›;
  have := ‹∀ i, SecondCountableTopology (H i)›;
  have := ‹∀ i, LocallyCompactSpace (H i)›;
  have := ‹∀ i, T2Space (H i)›;
  ∀ (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (μC : ∀ i, Measure C[(D.symm δ).1 i])
    [∀ i, (μC i).IsHaarMeasure] [∀ i, (μC i).IsMulRightInvariant]
    (μJ : Measure J) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (μCJ : Measure C[(D.symm δ).2]) [μCJ.IsHaarMeasure] [μCJ.IsMulRightInvariant]
    (U : OpenSubgroup J), IsCompact (U : Set J) → (D.symm δ).2 ∈ U →
    IsTwistedCosetCondition (MonoidHom.id J) (D.symm δ).2 (U : Set J) →
    ∀ (μX : Measure X) (κ : ℝ≥0), 0 < κ →
    μX = κ • Measure.map D ((Measure.pi μ).prod μJ) →
    ∀ (M : Measure C[δ]) [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient C[δ])), IsCompatible C[δ] μX M ν →
    ∃ (νi : ∀ i, Measure (LeftQuotient C[(D.symm δ).1 i])) (c : ℝ),
      (∀ i, IsCompatible C[(D.symm δ).1 i] (μ i) (μC i) (νi i)) ∧ 0 < c ∧
      ∀ f : ∀ i, H i → ℂ,
        orbitalIntegral δ ν (splitProductFunction D f (U : Set J)) =
          (c : ℂ) * ∏ i, orbitalIntegral ((D.symm δ).1 i) (νi i) (f i)

set_option maxHeartbeats 1500000 in
/-- Compare the quotient measure from the product formula with the given one
using uniqueness of Haar measures and compatible quotient measures. -/
theorem splitOrbitalProductScalar : SplitOrbitalProductScalarStatement D δ := by
  intro μ _ _ μC _ _ μJ _ _ μCJ _ _ U hU hδU hcoset μX κ hκ hμX M _ _ _ ν hν
  classical
  have hCl (i : Fin m) : IsClosed (C[(D.symm δ).1 i] : Set (H i)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
  have hCJ : IsClosed (C[(D.symm δ).2] : Set J) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
  have hC : IsClosed (C[δ] : Set X) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
  let _ := fun i => (hCl i).locallyCompactSpace
  let _ := hCJ.locallyCompactSpace
  let _ := hC.locallyCompactSpace
  have : ∀ i, (μ i).Regular := fun i => regular_of_isHaarMeasure (μ i)
  have : ∀ i, (μC i).Regular := fun i => regular_of_isHaarMeasure (μC i)
  have : μJ.Regular := regular_of_isHaarMeasure μJ
  have : μCJ.Regular := regular_of_isHaarMeasure μCJ
  have hex (i : Fin m) : ∃ νi : Measure (LeftQuotient C[(D.symm δ).1 i]),
      IsCompatible C[(D.symm δ).1 i] (μ i) (μC i) νi :=
    compatibleMeasureExists _ (hCl i) (μ i) (μC i)
  choose νi hνi using hex
  obtain ⟨νJ, hνJ⟩ := compatibleMeasureExists _ hCJ μJ μCJ
  obtain ⟨M₀, ν₀, hM₀f, hM₀o, hM₀r, hc₀, hprod, _⟩ :=
    splitTwistedOrbital_product D (fun _ => MonoidHom.id _) (fun _ => continuous_id)
      (MonoidHom.id _) continuous_id (MonoidHom.id _) (fun _ => rfl) δ
      μ μC νi hνi μJ U hU (fun _ h => h) hδU μCJ νJ hνJ hcoset
  let _ := hM₀f
  let _ := hM₀o
  let _ := hM₀r
  obtain ⟨s, hs, hM⟩ := exists_eq_smul_of_isMulRightInvariant M₀ M
  have hνs : s • ν = κ • ν₀ := IsCompatible.smul_eq_smul hC hc₀ hν hμX hM
  let a := (μJ (U : Set J) / μCJ (Subtype.val ⁻¹' (U : Set J))).toReal
  obtain ⟨ha, hatop⟩ := unitMass_pos_lt_top (MonoidHom.id J) continuous_id
    (D.symm δ).2 U hU μJ μCJ
  have ha' : 0 < a := ENNReal.toReal_pos ha.ne' hatop.ne
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  refine ⟨νi, (κ : ℝ) * a / s, hνi, div_pos (mul_pos (NNReal.coe_pos.mpr hκ) ha') hs', ?_⟩
  intro f
  have heq : (s : ℂ) * orbitalIntegral δ ν (splitProductFunction D f (U : Set J)) =
      (κ : ℂ) * orbitalIntegral δ ν₀ (splitProductFunction D f (U : Set J)) := by
    have h := congrArg (fun η => ∫ q, twistedOrbitFunction (MonoidHom.id _) δ
      (splitProductFunction D f (U : Set J)) q ∂η) hνs
    simp only [integral_smul_nnreal_measure] at h
    simpa only [orbitalIntegral, twistedOrbitalIntegral, NNReal.smul_def, Complex.real_smul] using h
  have hprod' : orbitalIntegral δ ν₀ (splitProductFunction D f (U : Set J)) =
      (∏ i, orbitalIntegral ((D.symm δ).1 i) (νi i) (f i)) * (a : ℂ) := hprod f
  rw [hprod'] at heq
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs'.ne'
  apply mul_left_cancel₀ hsC
  rw [heq]
  field_simp [hsC]

end Product

end Langlands.TraceFormula
