import Langlands.TraceFormula.Ordinary.SpectralMeasurability

/-! # Restriction of the transpose of induction to conull sets of twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.InducingFamilies

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] (P : L.InducingFamilies.{0})
  {M N : S.Levi}

/-- A separate conull set on each inducing axis. -/
structure Conull where
  domain : ∀ {M N : S.Levi} (h : M ≤ N), P.disc M → Set (L.RelativeTwists h)
  measurable : ∀ {M N : S.Levi} (h : M ≤ N) ρ, MeasurableSet (domain h ρ)
  full : ∀ {M N : S.Levi} (h : M ≤ N) ρ, ∀ᵐ ξ ∂P.axis h, ξ ∈ domain h ρ

namespace Conull

variable {P} (U : P.Conull)

theorem diagonal_mem (ρ : P.disc M) (ξ : L.RelativeTwists (le_refl M)) :
    ξ ∈ U.domain (le_refl M) ρ := by
  by_contra hξ
  have hz := ae_iff.mp (U.full (le_refl M) ρ)
  have he : {x | ¬ x ∈ U.domain (le_refl M) ρ} = Set.univ :=
    Set.eq_univ_of_forall fun x => (Subsingleton.elim ξ x) ▸ hξ
  rw [he, P.normalized] at hz
  exact one_ne_zero hz

/-- Keep every branch for the pushforward measure. Use zero multiplicity
at excluded twists when forming the transpose. -/
def families : L.InducingFamilies.{0} where
  disc := P.disc
  countable := P.countable
  axis := P.axis
  haar := P.haar
  normalized := P.normalized
  constituents h ρ ξ := if ξ ∈ U.domain h ρ then P.constituents h ρ ξ else 0
  branch := P.branch
  measurable := P.measurable
  regular h ρ := by
    filter_upwards [U.full h ρ, P.regular h ρ] with ξ hξ hr
    exact (ite_eq_left hξ).trans hr
  diagonal M ρ ξ := (ite_eq_left (U.diagonal_mem ρ ξ)).trans (P.diagonal M ρ ξ)

theorem spectralMeasure (N : S.Levi) :
    U.families.spectralMeasure N = P.spectralMeasure N := rfl

theorem ae_constituents (h : M ≤ N) (ρ : P.disc M) :
    U.families.constituents h ρ =ᵐ[P.axis h] P.constituents h ρ :=
  (U.full h ρ).mono fun _ hξ => ite_eq_left hξ

theorem mem_iff (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h) (π : L.Rep N) :
    π ∈ U.families.constituents h ρ ξ ↔ ξ ∈ U.domain h ρ ∧ π ∈ P.constituents h ρ ξ := by
  by_cases hξ : ξ ∈ U.domain h ρ <;> simp [families, hξ]

theorem spectrum_subset (N : S.Levi) : U.families.spectrum N ⊆ P.spectrum N := by
  rintro π ⟨M,h,ρ,ξ,hπ⟩
  exact ⟨M,h,ρ,ξ,((U.mem_iff h ρ ξ π).mp hπ).2⟩

/-- A list for all twists is still exhaustive on each conull set. -/
def lists (l : P.TwistLists N) : U.families.TwistLists N where
  entry := l.entry
  measurable := l.measurable
  cover M h ρ π ξ hπ := l.cover M h ρ π ξ ((U.mem_iff h ρ ξ π).mp hπ).2
  multiplicity M h ρ := by
    have hm := (l.multiplicity M h ρ).indicator
      ((U.measurable h ρ).preimage (measurable_snd (α := L.Rep N)))
    convert hm using 1
    funext ⟨π,ξ⟩
    by_cases hξ : ξ ∈ U.domain h ρ <;> simp [Set.indicator, families, hξ]

variable {t : ℝ} (C : GlobalLabels.{w} P t)

/-- The discrete labels are unchanged, including those on the diagonal. -/
def labels : GlobalLabels.{w} U.families t where
  component := C.component
  central := C.central
  level := C.level
  same := C.same
  labels := C.labels
  classes := C.classes
  represents := C.represents

variable {C} (D : OutsideData C)

/-- Use the original Euler products, axes and measures. -/
def outside : OutsideData (U.labels C) where
  E := D.E
  R := D.R
  roots := D.roots
  a := D.a
  levi := D.levi
  above := D.above
  positive := D.positive
  parabolic := D.parabolic
  adjoint := D.adjoint
  products := D.products
  parameter := D.parameter
  continuous := D.continuous
  continuous_inv := D.continuous_inv
  additive := D.additive
  haar := D.haar

variable {π : L.Rep N}

theorem twist_mem (x : U.families.Occurrence N π) : x.twist ∈ U.domain x.le x.rho :=
  ((U.mem_iff x.le x.rho x.twist π).mp (Multiset.count_pos.mp (Fin.pos x.copy))).1

private theorem count_eq (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h)
    (hξ : ξ ∈ U.domain h ρ) (π : L.Rep N) :
    (U.families.constituents h ρ ξ).count π = (P.constituents h ρ ξ).count π := by
  simp only [families, ite_eq_left hξ]

/-- Preserve the copy number in the retained part of the transpose row. -/
def occurrences (π : L.Rep N) : U.families.Occurrence N π ≃
    {x : P.Occurrence N π // x.twist ∈ U.domain x.le x.rho} where
  toFun x := ⟨⟨x.source, x.le, x.rho, x.twist,
    Fin.cast (U.count_eq x.le x.rho x.twist (U.twist_mem x) π) x.copy⟩, U.twist_mem x⟩
  invFun x := ⟨x.val.source, x.val.le, x.val.rho, x.val.twist,
    Fin.cast (U.count_eq x.val.le x.val.rho x.val.twist x.property π).symm x.val.copy⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coefficient (π : L.Rep N) :
    spectralCoefficient (U.outside D) N π =
      ∑' x : {x : P.Occurrence N π // x.twist ∈ U.domain x.le x.rho},
        S.weight N x.val.source * D.weight x.val.le x.val.rho x.val.twist :=
  (U.occurrences π).tsum_eq (fun x =>
    S.weight N x.val.source * D.weight x.val.le x.val.rho x.val.twist)

theorem coefficient_eq (π : L.Rep N)
    (hπ : ∀ x : P.Occurrence N π, x.twist ∈ U.domain x.le x.rho) :
    spectralCoefficient (U.outside D) N π = spectralCoefficient D N π := by
  rw [U.coefficient D π]
  exact (Equiv.subtypeUnivEquiv hπ).tsum_eq
    (fun x : P.Occurrence N π => S.weight N x.source * D.weight x.le x.rho x.twist)

end Conull
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.InducingFamilies
