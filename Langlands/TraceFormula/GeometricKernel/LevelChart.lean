import Langlands.TraceFormula.GeometricKernel.ChartKernel
import Langlands.TraceFormula.GeometricKernel.ClassSubsum
import Langlands.TraceFormula.TwistedDiscrete.LevelTest

/-! # Geometric class expansions on the compact part of the level test space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces TwistedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G

theorem level_mem_restrictions {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {hG : IsConnectedReductive G} {K : Subgroup (B)} (hK : IsOpen (K : Set (B)))
    {f : H → ℂ} (hf : LevelTest hs hG K f) (hc : HasCompactSupport f) :
    f ∈ restrictions F G := by
  obtain ⟨g,hg⟩ := exists_restrict_test hG hf.1 hc hf.2.1 hK hf.2.2.1
  exact ⟨g,funext hg⟩

variable [IsAffineHom G.X.hom] (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

attribute [local instance] Data.mono

/-- The contribution of a set of coarse classes to the norm-one chart integral. -/
def chartClassSubsum (U : Set (Classes θ)) (f : H → ℂ) (p : V D.torus) : ℂ :=
  D.classSubsum b 1 U (compactLift D.reductive f) p

/-- Any lift with the prescribed central average gives the same class subsum. -/
theorem chartClassSubsum_eq (U : Set (Classes θ)) {g : A → ℂ} {f : H → ℂ}
    (he : canonicalNormOneAverage F G D.reductive g = f) :
    D.chartClassSubsum b U f = D.classSubsum b 1 U g := by
  have ha : average D.reductive (compactLift D.reductive f) = average D.reductive g := by
    rw [average_compactLift,average_eq_comp_projection D.reductive g,he]
  funext p
  refine tsum_congr fun o => ?_
  rw [D.integrated_congr b 1 o.val ha]

local notation "R" => roots b.perm
local notation "dν" => D.chartRadicalMeasure b
local notation "ρ" => D.chartRow b
local notation "d₀" => Nat.card (Orbit b.perm)

variable {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {K : Subgroup (FiniteAdelicGroupPoints F G)} (hK : IsOpen (K : Set (FiniteAdelicGroupPoints F G)))
  {f : normOneSubgroup F G → ℂ} (hf : LevelTest hs D.reductive K f) (hc : HasCompactSupport f)

include hθ hK hf hc

set_option maxHeartbeats 900000 in
theorem level_chartKernel (I : Index b.perm) (x y : A) :
    (∀ n, Summable (fun m => ρ f I x y m n)) ∧
    (∀ m, Integrable (ρ f I x y m) (dν I)) ∧
    Summable (fun m => ∫ n, ‖ρ f I x y m n‖ ∂dν I) ∧
    Integrable (fun n => ∑' m, ρ f I x y m n) (dν I) ∧
    HasSum (fun m => ∫ n, ρ f I x y m n ∂dν I) (D.chartKernel b f I x y) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := D.chartKernel_comparison b hθ
    (liftTest D.reductive ⟨f,level_mem_restrictions hK hf hc⟩) f
    (canonicalNormOneAverage_compactLift D.reductive f) I x y
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

include hb

theorem level_chartIntegral :
    (∀ p, Integrable (D.chartDiagonal b f p) (μ)) ∧
    D.chartIntegral b f ∈ polynomialFunctions (V D.torus) (d₀) ∧
    ∀ z : V D.torus, (∀ a, D.chamber.root a z = 0) → ∀ u,
      D.chartIntegral b f (u + z) = D.chartIntegral b f u :=
  D.chartIntegral_polynomial b hθ hb ⟨f,level_mem_restrictions hK hf hc⟩

set_option maxHeartbeats 800000 in
theorem level_chartClassSubsum (U : Set (Classes θ)) :
    D.chartClassSubsum b U f ∈ polynomialFunctions (V D.torus) (d₀) ∧
    ∀ p, D.chartClassSubsum b U f p + D.chartClassSubsum b Uᶜ f p = D.chartIntegral b f p := by
  let g := liftTest D.reductive ⟨f,level_mem_restrictions hK hf hc⟩
  have he := (D.chartIntegral_eq b hθ hb g f (canonicalNormOneAverage_compactLift D.reductive f)).2
  rw [he]
  exact ⟨D.classSubsum_polynomial b hθ hb (ω := 1) continuous_const (fun _ _ => rfl)
    (fun _ _ => rfl) U g,D.classSubsum_add_compl b hθ hb (ω := 1) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) U g⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
