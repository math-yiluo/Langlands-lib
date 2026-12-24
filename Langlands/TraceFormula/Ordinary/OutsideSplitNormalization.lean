import Langlands.TraceFormula.Ordinary.OutsideRadicalSign
import Langlands.TraceFormula.Ordinary.OutsideSplitIntersection
import Langlands.TraceFormula.Ordinary.OutsideSplitAmbient

/-! # Normalizing factors with the opposite radical in split rank one -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Filter Langlands.GMFamily Langlands.Global Langlands.Stabilization.Global
open scoped Topology RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V T : Finset (FinitePlace K)}

/-- The unramified quotient for `ρ_{Q|P}` at the given norm twist. -/
def pairRatio (V : Finset (FinitePlace K)) (Q P : Finset ℝ) (u : ℝ) : ℂ :=
  pairL χ V Q P u 0 / pairL χ V Q P u 1

/-- Half of the dual increment in the torus coordinate. -/
def halfIncrement (Λ : StrongDual ℝ axis) : ℝ := Λ (restrictedRoot axis 2) / 4

theorem halfIncrement_inner (u : axis) : halfIncrement (innerSL ℝ u) = u.val / 2 := by
  rw [halfIncrement, innerSL_apply_apply, real_inner_comm]
  change coord axis u.val 2 / 4 = _
  linarith [coroot_coord u.val]

/-- Equation (3.7), using the ordered pair `Q | opp Q`. -/
def normalizingFamily (V : Finset (FinitePlace K)) (x : ℝ) : Family axis :=
  fun Q Λ => (pairRatio χ V Q (opp Q) x)⁻¹ * pairRatio χ V Q (opp Q) (x + halfIncrement Λ)

theorem normalizingFamily_eq (x : ℝ) :
    normalizingFamily χ V x = Chamber.halfShift axis chamber (lowerL χ V) (upperL χ V) x := by
  funext Q Λ
  have h₁ : 2 * x = coord axis x 2 := by linarith [coroot_coord x]
  have h₂ : 2 * (x + halfIncrement Λ) = coord axis x 2 + Λ (restrictedRoot axis 2) / 2 := by
    unfold halfIncrement
    linarith
  simp only [normalizingFamily, pairRatio, pairL_opp, Chamber.halfShift, Chamber.ratio,
    Chamber.value, chamber, Finset.prod_singleton, h₁, h₂]

/-- The weight in the normalizing factor indexed by the upper chamber. -/
def lowerWeight (K : Type) [Field K] [NumberField K] (β : chamber) : Satake.Weight (spectrum K) :=
  (upperWeight K β).inverse

variable (h : ramified χ ⊆ V) {L : Submodule ℝ ℝ}

theorem lower_order : Satake.FiniteOrder (lowerWeight K) (family χ V h) :=
  finiteOrder_inverse χ (1 / 2) (by norm_num) chamber h

/-- The coefficient in (3.8) with the positive root corresponding to the upper triangle. -/
def normalizingCoefficient (h : ramified χ ⊆ V) : Coefficients axis :=
  Satake.r roots axis (lowerWeight K) (family χ V h) (lower_order χ h)

theorem normalizing_self : normalizingCoefficient χ h axis = 1 :=
  Satake.r_self root_set axis_levi upper_chamber (lower_order χ h)

theorem normalizing_estimate (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (normalizingCoefficient χ h L) :=
  Satake.estimate root_set axis_levi upper_chamber (lower_order χ h) hL

theorem normalizing_change (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T) :
    normalizingCoefficient χ h L = combine roots axis (normalizingCoefficient χ (h.trans i))
      (finiteCoefficient (T \ V) (Satake.blocks (lowerWeight K) (family χ V h))
        roots axis chamber) L :=
  Satake.change root_set axis_levi upper_chamber (lower_order χ h) hL i

theorem normalizing_sign (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    (x : ↥(axis ⊓ Lᗮ)) :
    normalizingCoefficient χ h L x = radicalSign axis L * coefficient χ h L x :=
  Satake.r_opposite root_set axis_levi upper_chamber hL (order χ h) (lower_order χ h)
    (fun _ _ hv => opposite χ (1 / 2) (by norm_num) hu h hv) (fun _ => rfl) x

theorem normalizing_ambient (hu : χ.IsUnitary) (x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) :
    normalizingCoefficient χ h ⊥ x = -coefficient χ h ⊥ x := by
  have hn : radicalSign axis ⊥ = -1 := by
    rw [radicalSign, Submodule.bot_orthogonal_eq_top, inf_top_eq, axis, finrank_top,
      Module.finrank_self, pow_one]
  rw [normalizing_sign χ h hu ambient, hn, neg_one_mul]

theorem normalizing_limit (hu : χ.IsUnitary) {x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)}
    (hx : x ∈ regularSet roots axis (jointDomain (lowerL χ V) (upperL χ V)) ⊥) :
    Tendsto (fun u : axis => cM roots axis (normalizingFamily χ V x) (innerSL ℝ u))
      (approach roots axis) (𝓝 (normalizingCoefficient χ h ⊥ x)) := by
  have hs : subsystem roots ⊥ = roots := by
    refine Finset.filter_true_of_mem fun β _ => ?_
    exact Subsingleton.elim _ _
  have ht := Satake.chamber_limit root_set axis_levi upper_chamber (lower_order χ h) ambient
    (lower_products χ h) (upper_products χ h)
    (fun _ _ hv => (opposite χ (1 / 2) (by norm_num) hu h hv).symm)
    (fun β => (neg_neg (upperWeight K β).scale).symm) hx
  rw [hs, Finset.inter_eq_left.mpr (show chamber ⊆ roots from fun _ hb =>
    (chamber_root upper_chamber hb).1), ← normalizingFamily_eq] at ht
  exact ht

theorem normalizing_eq_of_ambient (ψ : HeckeCharacter K) (g : ramified ψ ⊆ V)
    (hu : χ.IsUnitary) (hu' : ψ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    (x y : ↥(axis ⊓ Lᗮ)) (he : ∀ v (hv : v ∉ V),
      ambientClass ((twistedFamily ψ g y).value v hv) =
        ambientClass ((twistedFamily χ h x).value v hv)) :
    normalizingCoefficient ψ g L y = normalizingCoefficient χ h L x := by
  rw [normalizing_sign ψ g hu' hL, normalizing_sign χ h hu hL,
    coefficient_eq_of_ambient χ h ψ g hu hL x y he]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
