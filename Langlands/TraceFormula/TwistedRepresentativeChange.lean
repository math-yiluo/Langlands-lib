import Langlands.TraceFormula.TwistedOrbitalTermInvariance
import Langlands.TraceFormula.SingleOrbitSimpleTrace
import Langlands.TraceFormula.CompactTwistedTraceGeometry

/-! # Changing the representatives of twisted classes

A family of contributing twisted classes (`ContributingTwistedClasses`) fixes one representative
in each `Γ`-twisted class on which some twisted conjugate of the test function is nonzero. Any other
choice of one representative in each of these classes is again such a family
(`ContributingTwistedClasses.reselect`). The geometric side of the simple trace formula
(`SimpleTraceGeometricExpansion`) does not depend on the choice: if it holds for one family of
representatives, it holds for any family of `Γ`-twisted conjugates of them, by the transport of
admissible measure triples along a twisted conjugacy
(`exists_isCompatible_of_isTwistedConjugate`). -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.QuotientIntegration Langlands.BaseChange Langlands.JacquetLanglands

namespace Langlands.TraceFormula

universe u

section Classes

variable {G : Type u} [Group G] {Γ : Subgroup G} {θ : G →* G} {f : G → ℂ}

/-- If some twisted conjugate of `γ` is not a zero of `f`, the same holds for every
`Γ`-twisted conjugate `γ'` of `γ`. -/
theorem exists_twistedConj_ne_zero_of_isTwistedConjugate {γ γ' : G}
    (hγ : IsTwistedConjugate Γ θ γ γ') (h : ∃ x : G, f (twistedConj θ x γ) ≠ 0) :
    ∃ x : G, f (twistedConj θ x γ') ≠ 0 := by
  obtain ⟨g, -, hg⟩ := hγ
  obtain ⟨x, hx⟩ := h
  refine ⟨g⁻¹ * x, ?_⟩
  change twistedConj θ g γ = γ' at hg
  rw [← hg, twistedConj_mul, mul_inv_cancel_left]
  exact hx

/-- **Reselecting representatives.** For a family `r` of contributing twisted classes and a
family `r'` with `r' j` a `Γ`-twisted conjugate of the representative `r j` for every `j`, the
points `r' j` are the representatives of a family of contributing twisted classes with the same
number of classes. -/
def ContributingTwistedClasses.reselect (r : ContributingTwistedClasses Γ θ f)
    (r' : Fin r.count → Γ)
    (h : ∀ j, IsTwistedConjugate Γ θ (r.representative j : G) (r' j : G)) :
    ContributingTwistedClasses Γ θ f where
  count := r.count
  representative := r'
  distinct i j hij := r.distinct i j (((h i).trans hij).trans (h j).symm)
  contributes i := exists_twistedConj_ne_zero_of_isTwistedConjugate (h i) (r.contributes i)
  covers γ hγ := (r.covers γ hγ).imp fun i hi => (h i).symm.trans hi

@[simp] theorem ContributingTwistedClasses.reselect_count (r : ContributingTwistedClasses Γ θ f)
    (r' : Fin r.count → Γ)
    (h : ∀ j, IsTwistedConjugate Γ θ (r.representative j : G) (r' j : G)) :
    (r.reselect r' h).count = r.count :=
  rfl

theorem ContributingTwistedClasses.reselect_representative
    (r : ContributingTwistedClasses Γ θ f) (r' : Fin r.count → Γ)
    (h : ∀ j, IsTwistedConjugate Γ θ (r.representative j : G) (r' j : G)) (j : Fin r.count) :
    (r.reselect r' h).representative j = r' j :=
  rfl

end Classes

section Expansion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The geometric expansion for other representatives.** If the geometric side of the simple
trace formula for `f` equals `t` with the representatives `r j`, it equals `t` with any
`Γ`-twisted conjugates `r' j` of them. -/
theorem SimpleTraceGeometricExpansion.of_isTwistedConjugate (Γ : Subgroup G) (θ : G →* G)
    (μG : Measure G) [μG.IsMulLeftInvariant] (f : G → ℂ) (t : ℂ) {m : ℕ} {r r' : Fin m → Γ}
    (h : ∀ j, IsTwistedConjugate Γ θ (r j : G) (r' j : G))
    (hexp : SimpleTraceGeometricExpansion Γ θ μG f t r) :
    SimpleTraceGeometricExpansion Γ θ μG f t r' := by
  intro _ _ _ _ μC' _ _ _ νC' νD' hνC' hνD'
  let _ : ∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θ (r j : G))) :=
    fun _ => borel _
  have _ : ∀ j, BorelSpace (LeftQuotient (twistedCentralizer θ (r j : G))) := fun _ => ⟨rfl⟩
  let _ : ∀ j, MeasurableSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ (r j : G)))) :=
    fun _ => borel _
  have _ : ∀ j, BorelSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ (r j : G)))) :=
    fun _ => ⟨rfl⟩
  choose μC hμC hfin hpos νC νD hνC hνD hvol hint using fun j =>
    exists_isCompatible_of_isTwistedConjugate Γ θ (h j).symm μG (μC' j) (νC' j) (νD' j)
      (hνC' j) (hνD' j)
  have _ : ∀ j, (μC j).IsMulRightInvariant := hμC
  have _ : ∀ j, IsFiniteMeasureOnCompacts (μC j) := hfin
  have _ : ∀ j, (μC j).IsOpenPosMeasure := hpos
  obtain ⟨hfin', hint', ht⟩ := hexp μC νC νD hνC hνD
  refine ⟨fun j => hvol j ▸ hfin' j, fun j => ((hint j f).1).mp (hint' j), ?_⟩
  rw [ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hvol j, (hint j f).2]

/-- The geometric expansion for a reselected family of contributing twisted classes. -/
theorem SimpleTraceGeometricExpansion.reselect (Γ : Subgroup G) (θ : G →* G)
    (μG : Measure G) [μG.IsMulLeftInvariant] {f : G → ℂ} (t : ℂ)
    (r : ContributingTwistedClasses Γ θ f) (r' : Fin r.count → Γ)
    (h : ∀ j, IsTwistedConjugate Γ θ (r.representative j : G) (r' j : G))
    (hexp : SimpleTraceGeometricExpansion Γ θ μG f t r.representative) :
    SimpleTraceGeometricExpansion Γ θ μG f t (r.reselect r' h).representative :=
  (SimpleTraceGeometricExpansion.of_isTwistedConjugate Γ θ μG f t h hexp :
    SimpleTraceGeometricExpansion Γ θ μG f t r')

end Expansion

end Langlands.TraceFormula
