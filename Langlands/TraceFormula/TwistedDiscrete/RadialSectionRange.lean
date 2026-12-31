import Langlands.Analysis.LaplaceShiftGrowth
import Langlands.TraceFormula.TwistedDiscrete.RadialEigenchain
import Langlands.TraceFormula.TwistedDiscrete.LowEigenblocks

/-! # The spectral range of Hilbert-valued radial sections -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G

variable {V Idx : Type*} [AddCommGroup V] [Module ℝ V] [Fintype Idx]

/-- A Hilbert-valued solution of the radial equation. Only differentiation
on lines in the given directions is required. -/
def HasRadialSections (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ A E) (s : ℝ) (v : Idx → V) (u : V → E) : Prop :=
  (∀ x j, ContDiff ℝ 2 (fun t : ℝ => u (x + t • v j))) ∧
  ∀ x, HasEllipticImage hs X ρ (u x) ((s : ℂ) • u x +
    ∑ j, deriv (deriv (fun t : ℝ => u (x + t • v j))) 0)

variable {s R : ℝ} {v : Idx → V} {u : V → E} {a : Idx → ℝ}

private theorem inner_second {f : ℝ → E} (hf : ContDiff ℝ 2 f) (y : E) :
    deriv (deriv (fun t => ⟪y, f t⟫_ℂ)) 0 = ⟪y, deriv (deriv f) 0⟫_ℂ := by
  let L := (innerSL ℂ y).restrictScalars ℝ
  have he : deriv (L ∘ f) = L ∘ deriv f := funext fun x =>
    (L.hasFDerivAt.comp_hasDerivAt x (hf.differentiable (by decide) x).hasDerivAt).deriv
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  change deriv (deriv (L ∘ f)) 0 = L _
  rw [he]
  exact (L.hasFDerivAt.comp_hasDerivAt 0 (hd.differentiable (by decide) 0).hasDerivAt).deriv

include hρ in
/-- Pairing with a smooth eigenrow subtracts the section parameter from the
elliptic eigenvalue and leaves a scalar Laplace equation. -/
theorem HasRadialSections.inner {q : ℂ} {y : E} (h : HasRadialSections hs X ρ s v u)
    (hy : SmoothEigenrow hs X ρ y q) :
    (fun b => ⟪y, u b⟫_ℂ) ∈ laplaceProfiles v (q - s) := by
  refine ⟨fun x j => ((innerSL ℂ y).restrictScalars ℝ).contDiff.comp (h.1 x j), fun x => ?_⟩
  have hi : HasEllipticImage hs X ρ y ((star q) • y) := by
    refine ⟨hy.1, fun z => ?_⟩
    rw [hy.2 z, inner_smul_left, starRingEnd_apply, star_star]
  have he := hi.pairing hρ (h.2 x)
  rw [inner_smul_left, starRingEnd_apply, star_star, inner_add_right,
    inner_smul_right, inner_sum] at he
  rw [sub_mul, sub_eq_iff_eq_add'.mpr he]
  exact Finset.sum_congr rfl fun j _ => inner_second (h.1 x j) y

include hρ in
theorem HasRadialSections.orthogonal {q : ℂ} {y : E} (h : HasRadialSections hs X ρ s v u)
    (W : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ W]
    (hshift : ∀ f ∈ W, ∀ b, (fun x => f (b + x)) ∈ W)
    (hg : ∀ f ∈ W, ∀ j, HasStepGrowth (v j) (a j) f ∧ HasStepGrowth (-v j) (a j) f)
    (hm : (fun b => ⟪y, u b⟫_ℂ) ∈ W) (hy : SmoothEigenrow hs X ρ y q)
    (hq : s + ∑ j, a j ^ 2 < ‖q‖) (b : V) : ⟪y, u b⟫_ℂ = 0 := by
  by_contra hne
  have hne' : y ≠ 0 := by rintro rfl; simp at hne
  have hnz : (fun b => ⟪y, u b⟫_ℂ) ≠ 0 := fun e => hne (congrFun e b)
  have hb := laplaceProfiles.re_le W hshift hg hm (h.inner hρ hy) hnz
  have hunit : ‖((‖y‖ : ℂ)⁻¹) • y‖ = 1 := by
    simp [norm_smul, hne']
  have hu : SmoothEigenrow hs X ρ (((‖y‖ : ℂ)⁻¹) • y) q :=
    (smoothEigenblock hs X ρ q).smul_mem _ hy
  have hq' := hu.one_le_re hs X hρ hunit
  have hn : ‖q‖ = q.re := by
    calc
      _ = ‖(q.re : ℂ)‖ := congrArg norm (Complex.conj_eq_iff_re.mp (hy.real hρ hne')).symm
      _ = q.re := by rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hq')]
  rw [hn] at hq
  rw [Complex.sub_re, Complex.ofReal_re] at hb
  linarith

include hρ in
/-- The discrete resolution at the chosen level recovers a vector from
orthogonality to the high blocks when the low sum is finite dimensional. -/
theorem mem_lowEigenblocks_of_orthogonal [CompleteSpace E]
    (hd : discretePart ρ ≤ (⨆ q, smoothEigenblock hs X ρ q).topologicalClosure)
    (hfin : FiniteDimensional ℂ (lowEigenblocks hs X ρ U R)) {z : E}
    (hz : z ∈ fixedIn ρ (discretePart ρ) (finiteLevel U : Set A))
    (ho : ∀ q : ℂ, R < ‖q‖ → ∀ y ∈ discreteEigenblock hs X ρ U q, ⟪y, z⟫_ℂ = 0) :
    z ∈ lowEigenblocks hs X ρ U R := by
  let L := lowEigenblocks hs X ρ U R
  let : FiniteDimensional ℂ L := hfin
  let w := z - L.starProjection z
  have hL : L ≤ fixedIn ρ (discretePart ρ) (finiteLevel U : Set A) :=
    iSup_le fun _ => inf_le_left
  have hw : w ∈ fixedIn ρ (discretePart ρ) (finiteLevel U : Set A) :=
    Submodule.sub_mem _ hz (hL (L.starProjection_apply_mem z))
  have ht : (⨆ q, discreteEigenblock hs X ρ U q).topologicalClosure ≤ (ℂ ∙ w)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun q y hy => ?_)
      (Submodule.isClosed_orthogonal _)
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    by_cases hq : ‖q‖ ≤ R
    · have hy' : y ∈ L := (le_iSup (fun q : {q : ℂ // ‖q‖ ≤ R} =>
        discreteEigenblock hs X ρ U q.val) ⟨q, hq⟩) hy
      exact Submodule.inner_right_of_mem_orthogonal hy' (L.sub_starProjection_mem_orthogonal z)
    · have hq' := lt_of_not_ge hq
      have hp : L ≤ (ℂ ∙ y)ᗮ := by
        refine iSup_le fun t x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
        exact SmoothEigenrow.orthogonal hρ hy.2 hx.2 (fun e => hq (e ▸ t.property))
      have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hp (L.starProjection_apply_mem z))
      simp only [w, inner_sub_right, ho q hq' y hy, he, sub_zero]
  have hw' := ht (discreteEigenblock_dense hρ hd hw)
  have he : z = L.starProjection z := sub_eq_zero.mp
    (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw'))
  exact he.symm ▸ L.starProjection_apply_mem z

include hρ in
/-- All section values lie in one fixed spectral sum. Its cutoff depends on
the direction-wise growth bounds and the original eigenvalue. -/
theorem HasRadialSections.mem_low [CompleteSpace E] (h : HasRadialSections hs X ρ s v u)
    (W : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ W]
    (hshift : ∀ f ∈ W, ∀ b, (fun x => f (b + x)) ∈ W)
    (hg : ∀ f ∈ W, ∀ j, HasStepGrowth (v j) (a j) f ∧ HasStepGrowth (-v j) (a j) f)
    (hm : ∀ y, (fun b => ⟪y, u b⟫_ℂ) ∈ W)
    (hd : discretePart ρ ≤ (⨆ q, smoothEigenblock hs X ρ q).topologicalClosure)
    (hfin : FiniteDimensional ℂ (lowEigenblocks hs X ρ U R))
    (hR : s + ∑ j, a j ^ 2 ≤ R) (b : V)
    (hb : u b ∈ fixedIn ρ (discretePart ρ) (finiteLevel U : Set A)) :
    u b ∈ lowEigenblocks hs X ρ U R :=
  mem_lowEigenblocks_of_orthogonal hρ hd hfin hb fun _ hq y hy =>
    h.orthogonal hρ W hshift hg (hm y) hy.2 (hR.trans_lt hq) b

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
