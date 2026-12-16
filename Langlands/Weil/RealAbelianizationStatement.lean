import Langlands.Weil.Archimedean
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Real.Sqrt

/-! # The abelian coordinate on the real Weil group -/

noncomputable section

namespace Langlands.Weil.Archimedean.RealWeil

universe u
open scoped commutatorElement

/-- The component of a real unit, indexed as in the Weil group. -/
def negative (x : ℝˣ) : Bool := decide ((x : ℝ) < 0)

theorem continuous_negative : Continuous negative := by
  rw [continuous_bool_rng true]
  have he : negative ⁻¹' {true} = {x : ℝˣ | (x : ℝ) < 0} := by
    ext x
    simp [negative]
  rw [he]
  refine ⟨?_, isOpen_lt Units.continuous_val continuous_const⟩
  have h : {x : ℝˣ | (x : ℝ) < 0} = {x : ℝˣ | (x : ℝ) ≤ 0} := by
    ext x
    exact lt_iff_le_not_ge.trans (and_iff_left_of_imp fun hx h' => x.ne_zero (le_antisymm hx h'))
  rw [h]
  exact isClosed_le Units.continuous_val continuous_const

/-- A continuous section of the abelian coordinate as a map of spaces. -/
def abelianSection (x : ℝˣ) : RealWeil :=
  (Units.mk0 (Real.sqrt |(x : ℝ)| : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr x.ne_zero)).ne'), negative x)

theorem continuous_abelianSection : Continuous abelianSection := by
  refine Continuous.prodMk ?_ continuous_negative
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Units.continuous_val.abs)

@[simp]
theorem abelianCoordinate_section (x : ℝˣ) : abelianCoordinate (abelianSection x) = x := by
  apply Units.ext
  change ((if negative x then (-1 : ℝˣ) else 1) : ℝˣ).val *
    Complex.normSq (Real.sqrt |(x : ℝ)| : ℂ) = (x : ℝ)
  rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (abs_nonneg _)]
  by_cases h : (x : ℝ) < 0
  · simp [negative, h, abs_of_neg h]
  · simp [negative, h, abs_of_nonneg (not_lt.mp h)]

theorem abelianCoordinate_surjective : Function.Surjective abelianCoordinate :=
  fun x => ⟨abelianSection x, abelianCoordinate_section x⟩

/-- Descent along the abelian coordinate preserves and reflects continuity. -/
theorem continuous_iff_abelianCoordinate {A : Type u} [TopologicalSpace A] (ξ : ℝˣ → A) :
    Continuous ξ ↔ Continuous (ξ ∘ abelianCoordinate) := by
  refine ⟨fun h => h.comp abelianCoordinate.continuous, fun h => ?_⟩
  exact (h.comp continuous_abelianSection).congr fun x => by simp

/-- The kernel consists of single commutators with `j`. Every homomorphism to
an abelian group descends uniquely along this coordinate. -/
def AbelianizationStatement : Prop :=
  abelianCoordinate.toMonoidHom.ker = commutator RealWeil ∧
    (∀ w, abelianCoordinate w = 1 → ∃ z : ℂˣ, w = ⁅ofComplex z, j⁆) ∧
    ∀ {A : Type u} [CommGroup A] (χ : RealWeil →* A),
      ∃! ξ : ℝˣ →* A, ∀ w, χ w = ξ (abelianCoordinate w)

/-- A homomorphism of exponent dividing two on the real units factors
through the two signs. Continuity follows without any hypothesis on it. -/
theorem quadratic_real_units {A : Type u} [Group A] [TopologicalSpace A]
    (ξ : ℝˣ →* A) (hq : ∀ x, ξ x ^ 2 = 1) :
    (∀ x, ξ x = if negative x then ξ (-1) else 1) ∧ Continuous ξ := by
  have hp (x : ℝˣ) (hx : 0 < (x : ℝ)) : ξ x = 1 := by
    let y := Units.mk0 (Real.sqrt (x : ℝ)) (Real.sqrt_pos.mpr hx).ne'
    have hy : y ^ 2 = x := Units.ext (by rw [sq, Units.val_mul, ← sq]; exact Real.sq_sqrt hx.le)
    rw [← hy, map_pow, hq]
  have h (x : ℝˣ) : ξ x = if negative x then ξ (-1) else 1 := by
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx
    · have hn := hp (-x) (by simpa using hx)
      rw [show x = -1 * -x by simp, map_mul, hn, mul_one]
      simp [negative, hx]
    · simp [negative, hx.not_gt, hp x hx]
  refine ⟨h, ?_⟩
  exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then ξ (-1) else 1)).comp
    continuous_negative).congr fun x => (h x).symm

/-- The real quadratic or trivial character associated to a Weil homomorphism
of exponent dividing two. This also proves automatic continuity on the Weil side. -/
theorem AbelianizationStatement.quadratic (hab : AbelianizationStatement.{u})
    {A : Type u} [CommGroup A] [TopologicalSpace A]
    (χ : RealWeil →* A) (hq : ∀ w, χ w ^ 2 = 1) :
    Continuous χ ∧ ∃! ξ : ℝˣ →ₜ* A, (∀ w, χ w = ξ (abelianCoordinate w)) ∧
      (∀ x, ξ x ^ 2 = 1) ∧ ∀ x, ξ x = if negative x then χ j else 1 := by
  obtain ⟨ξ, h, hu⟩ := hab.2.2 χ
  have he : ∀ x, ξ x ^ 2 = 1 := by
    intro x
    obtain ⟨w, rfl⟩ := abelianCoordinate_surjective x
    rw [← h, hq]
  obtain ⟨hs, hc⟩ := quadratic_real_units ξ he
  refine ⟨((continuous_iff_abelianCoordinate ξ).mp hc).congr (fun w => (h w).symm),
    ⟨ξ, hc⟩, ⟨h, he, ?_⟩, ?_⟩
  · intro x
    rw [h j, abelianCoordinate_j]
    exact hs x
  · intro η hη
    exact ContinuousMonoidHom.ext fun x => DFunLike.congr_fun (hu η.toMonoidHom hη.1) x

end Langlands.Weil.Archimedean.RealWeil
