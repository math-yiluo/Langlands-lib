import Langlands.TraceFormula.Ordinary.OutsideSplitFrobenius
import Langlands.TraceFormula.Ordinary.OutsideReference

/-! # Outside coefficients for the split torus in `SL₂` -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Filter Langlands.GMFamily
open scoped Topology RealInnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Stabilization.Global
open Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.Stabilization.Local.WeightedCharacters
open Langlands.LocalFactor Langlands.LocalFactor.PadicAbelian

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

/-- In the coordinate `a ↦ diag(a, a⁻¹)`, the two roots are `a ↦ a^±2`. -/
def roots : Finset ℝ := {2, -2}

def chamber : Finset ℝ := {2}

abbrev axis : Submodule ℝ ℝ := ⊤

theorem root_set : IsRootSet roots := by
  refine ⟨by norm_num [roots], ?_, ?_⟩
  · intro x hx y hy
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      norm_num [roots, Real.inner_apply]
  · intro x hx y hy
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨2, by norm_num [Real.inner_apply]⟩
    · exact ⟨-2, by norm_num [Real.inner_apply]⟩
    · exact ⟨-2, by norm_num [Real.inner_apply]⟩
    · exact ⟨2, by norm_num [Real.inner_apply]⟩

theorem axis_levi : IsLeviSpace roots axis := by
  refine ⟨1, ?_⟩
  have he : roots.filter (fun x => ⟪x, (1 : ℝ)⟫ = 0) = ∅ := by
    norm_num [roots, Real.inner_apply, Finset.filter_insert]
  rw [leviSpaceOf, he]
  simp [axis]

theorem ambient : (⊥ : Submodule ℝ ℝ) ∈ leviSpaces roots axis := by
  have hz : centralSpace roots = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : x ∈ (ℝ ∙ (2 : ℝ))ᗮ :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx 2) (by simp [roots])
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Real.inner_apply] at h
    simpa using h
  rw [← hz]
  exact centralSpace_mem_leviSpaces root_set axis_levi

theorem upper_chamber : chamber ∈ parabolics roots axis := by
  refine mem_parabolics_iff.mpr ⟨1, ⟨Submodule.mem_top, ?_⟩, ?_⟩
  · intro x hx _
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [Real.inner_apply]
  · norm_num [chamber, posSet, roots, Real.inner_apply, Finset.filter_insert,
      Finset.filter_singleton]

/-- The coroot is `1` in this coordinate, so the scale converts the root to the coroot. -/
theorem coroot_coord (x : ℝ) : 1 / 2 * coord axis x 2 = x := by
  rw [coord, inner_restrictedRoot (show x ∈ axis from Submodule.mem_top), Real.inner_apply]
  ring

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V T : Finset (FinitePlace K)} (h : ramified χ ⊆ V)

/-- The root weight indexed by the upper reference chamber. -/
def upperWeight (K : Type) [Field K] [NumberField K] (_ : chamber) : Satake.Weight (spectrum K) :=
  weight K (1 / 2) (by norm_num)

def upperL (V : Finset (FinitePlace K)) (_ : ℝ) : PartialL :=
  Hecke.partialL χ (1 / 2) (by norm_num) V

def lowerL (V : Finset (FinitePlace K)) (_ : ℝ) : PartialL :=
  Hecke.partialL χ⁻¹ (-(1 / 2)) (by norm_num) V

theorem upper_products : Satake.Products (upperWeight K) (family χ V h) (upperL χ V) :=
  fun _ => upper_L χ (1 / 2) (by norm_num) h

theorem lower_products :
    Satake.Products (fun β => (upperWeight K β).inverse) (family χ V h) (lowerL χ V) :=
  fun _ => lower_L χ (1 / 2) (by norm_num) h

/-- The Euler product with the actual twisted adjoint action, for either radical. -/
theorem chamber_product {S : Finset ℝ} (hS : S ⊆ chamber) (Q : Finset ℝ) (t : ℝ → ℝ) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (Satake.twistedAction
        (Satake.weights Q (upperWeight K) (fun β => (upperWeight K β).inverse))
        (family χ V h) hS t v
        (lift (χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val))))))
      (Chamber.value S (Chamber.select Q (upperL χ V) (lowerL χ V)) t) :=
  (upper_products χ h).chamber (lower_products χ h) hS Q t _ (fun _ => rfl)

theorem order : Satake.FiniteOrder (upperWeight K) (family χ V h) :=
  finiteOrder χ (1 / 2) (by norm_num) chamber h

/-- The outside coefficient on the two Levi quotients of split rank one. -/
def coefficient (h : ramified χ ⊆ V) : Coefficients axis :=
  Satake.r roots axis (upperWeight K) (family χ V h) (order χ h)

theorem coefficient_self : coefficient χ h axis = 1 :=
  Satake.r_self root_set axis_levi upper_chamber (order χ h)

variable {L : Submodule ℝ ℝ}

theorem estimate (hL : L ∈ leviSpaces roots axis) : AnalyticEstimate (coefficient χ h L) :=
  Satake.estimate root_set axis_levi upper_chamber (order χ h) hL

theorem chamber_limit (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    {x : ↥(axis ⊓ Lᗮ)} (hx : x ∈ regularSet roots axis (jointDomain (upperL χ V) (lowerL χ V)) L) :
    Tendsto (fun u : axis => cM (subsystem roots L) axis
      (Chamber.halfShift axis (chamber ∩ subsystem roots L) (upperL χ V) (lowerL χ V) x)
      (innerSL ℝ u)) (approach (subsystem roots L) axis) (𝓝 (coefficient χ h L x)) :=
  Satake.chamber_limit root_set axis_levi upper_chamber (order χ h) hL
    (upper_products χ h) (lower_products χ h)
    (fun _ _ hv => opposite χ (1 / 2) (by norm_num) hu h hv) (fun _ => rfl) hx

theorem change (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T) :
    coefficient χ h L = combine roots axis (coefficient χ (h.trans i))
      (finiteCoefficient (T \ V) (Satake.blocks (upperWeight K) (family χ V h))
        roots axis chamber) L :=
  Satake.change root_set axis_levi upper_chamber (order χ h) hL i

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
