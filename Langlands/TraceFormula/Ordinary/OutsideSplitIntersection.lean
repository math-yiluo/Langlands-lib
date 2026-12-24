import Langlands.TraceFormula.Ordinary.OutsideSplitProduct
import Langlands.LocalFactor.WeilDeligneEulerSum

/-! # The adjoint action for an ordered pair of split rank-one parabolics -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Filter Langlands.GMFamily Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor Langlands.LocalFactor.PadicAbelian Langlands.Stabilization.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Stabilization.Local.WeightedCharacters
open scoped RealInnerProductSpace Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- Opposite chamber in the two-root system. -/
def opp (Q : Finset ℝ) := roots \ Q

theorem two_mem_opp (Q : Finset ℝ) : 2 ∈ opp Q ↔ 2 ∉ Q := by simp [opp, roots]

theorem opp_chamber {Q : Finset ℝ} (hQ : Q ∈ parabolics roots axis) :
    opp Q ∈ parabolics roots axis := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hQ
  refine mem_parabolics_iff.mpr ⟨-y, ⟨axis.neg_mem hy.1, fun β hb hn => ?_⟩, ?_⟩
  · rw [inner_neg_right]
    exact neg_ne_zero.mpr (hy.2 β hb hn)
  ext β
  rw [opp, Finset.mem_sdiff, mem_posSet, mem_posSet, inner_neg_right]
  by_cases hb : β ∈ roots
  · have hn : restrictedRoot axis β ≠ 0 := by
      intro he
      have hz := (restrictedRoot_eq_zero_iff_forall_inner axis β).mp he β Submodule.mem_top
      rw [inner_self_eq_zero] at hz
      subst β
      norm_num [roots] at hb
    simp only [hb, true_and, not_lt, neg_pos]
    exact (hy.2 β hb hn).le_iff_lt
  · simp [hb]

/-- The intersection used for `ρ_{Q|P}`. -/
def intersection (Q P : Finset ℝ) := radical P ⊓ radical (opp Q)

private theorem upper_inf_lower : upperRadical ⊓ lowerRadical = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨_, hd, h10, h20, h21⟩ := (mem_upperRadical g).mp hg.1
  obtain ⟨_, _, h01, h02, h12⟩ := (mem_lowerRadical g).mp hg.2
  change g = 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, h10, h20, h21, h01, h02, h12]

theorem intersection_same {Q P : Finset ℝ} (h : 2 ∈ P ↔ 2 ∈ Q) :
    intersection Q P = ⊥ := by
  by_cases hQ : 2 ∈ Q
  · simpa [intersection, radical, two_mem_opp, h, hQ] using upper_inf_lower
  · simpa [intersection, radical, two_mem_opp, h, hQ] using
      (inf_comm lowerRadical upperRadical).trans upper_inf_lower

theorem intersection_other {Q P : Finset ℝ} (h : ¬(2 ∈ P ↔ 2 ∈ Q)) :
    intersection Q P = radical P := by
  have he : radical (opp Q) = radical P := by
    simp only [radical, two_mem_opp, show 2 ∉ Q ↔ 2 ∈ P from by tauto]
  rw [intersection, he, inf_idem]

private theorem lie_bot : matrixLie (⊥ : Subgroup (ComplexGL 3)) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro X ⟨c, hc, _, hd⟩
  have he : c = fun _ => 1 := funext fun t => hc t
  rw [he] at hd
  exact (Submodule.mem_bot ℂ).mpr (hd.unique (hasDerivAt_const _ _))

private theorem stable_radical (Q : Finset ℝ) (t : ℂˣ) :
    ∀ X ∈ matrixLie (radical Q), matrixAd (torus t) X ∈ matrixLie (radical Q) := by
  unfold radical
  split
  · rw [lie_upperRadical]
    exact Adjoint.stable positive (torus_mem_levi t 1)
  · rw [lie_lowerRadical]
    exact Adjoint.stable negative (torus_mem_levi t 1)

/-- Conjugation on the Lie space of the intersection itself. -/
def rho (Q P : Finset ℝ) (t : ℂˣ) : Module.End ℂ (matrixLie (intersection Q P)) :=
  (matrixAd (torus t)).restrict (by
    by_cases h : 2 ∈ P ↔ 2 ∈ Q
    · rw [intersection_same h, lie_bot]
      simp
    · rw [intersection_other h]
      exact stable_radical P t)

private theorem euler_restrict_eq {A B : Submodule ℂ (Mat 3)} (h : A = B)
    (f : Module.End ℂ (Mat 3)) (ha : ∀ X ∈ A, f X ∈ A) (hb : ∀ X ∈ B, f X ∈ B) :
    eulerPolynomial (f.restrict ha) = eulerPolynomial (f.restrict hb) := by
  subst B
  rfl

theorem rho_poly (Q P : Finset ℝ) (t : ℂˣ) :
    eulerPolynomial (rho Q P t) =
      if 2 ∈ P ↔ 2 ∈ Q then 1 else eulerPolynomial (radicalAction P t) := by
  split
  next h =>
    have : Subsingleton (matrixLie (intersection Q P)) := by
      rw [intersection_same h, lie_bot]
      infer_instance
    exact eulerPolynomial_of_subsingleton _
  next h =>
    unfold rho radicalAction
    exact euler_restrict_eq (congrArg matrixLie (intersection_other h)) _ _ _

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K) {V : Finset (FinitePlace K)}

/-- Partial L-function of the ordered pair, at imaginary norm twist `u`. -/
def pairL (V : Finset (FinitePlace K)) (Q P : Finset ℝ) (u : ℝ) : ℂ → ℂ :=
  if 2 ∈ P ↔ 2 ∈ Q then fun _ => 1 else
    Chamber.value chamber (Chamber.select P (upperL χ V) (lowerL χ V)) (fun _ => 2 * u)

theorem pair_product (h : ramified χ ⊆ V) (Q P : Finset ℝ) (u : ℝ) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (rho Q P
        (χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val)) * twistAt v.val u)))
      (pairL χ V Q P u) := by
  by_cases he : 2 ∈ P ↔ 2 ∈ Q
  · simp only [pairL, rho_poly, ite_eq_left he]
    refine ⟨fun _ => analyticAt_const.meromorphicAt, Eventually.of_forall fun _ _ _ => ?_⟩
    simp
  · simpa only [pairL, rho_poly, ite_eq_right he] using radical_product χ h P u

theorem pairL_opp (Q : Finset ℝ) (u : ℝ) :
    pairL χ V Q (opp Q) u =
      Chamber.value chamber (Chamber.select Q (lowerL χ V) (upperL χ V)) (fun _ => 2 * u) := by
  funext s
  by_cases h : 2 ∈ Q <;> simp [pairL, two_mem_opp, Chamber.value, chamber, Chamber.select, h]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
