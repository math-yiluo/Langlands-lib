import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.Global.AdelicEisensteinFamilyCompactChange
import Langlands.Global.AdelicEisensteinTwistComparison
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.LocalWavePacketMainTermOriginReduction

/-! # Continuing a finite comparison of intertwining integrals to zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {D : InductionData F G}

local notation "Ad" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F

private theorem meromorphic_twisted_sum (X X' : InducingParabolic D M)
    {m : ℕ} (ψ : Fin m → Ad → ℂ) (c : Fin m → Param X.P → ℂ)
    {Ω : Set (Param X.P)} (hc : ∀ j, IsMeromorphicInCoordinatesOn (c j) Ω) (x : Ad) :
    IsMeromorphicInCoordinatesOn (fun s =>
      (∑ j, c j s * ψ j x) * X'.hK.heightPower (weylParameter X.l (𝟙 M) X'.π s) x)
      (⋂ _ : Fin m, Ω) := by
  let : FiniteDimensional ℂ (Param X.P) := finiteDimensional_complexCharacterParameter X.r D.hG
  have h := MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const hc (fun j => ψ j x)
  exact h.mul_exp (((complexParameterPairing F X'.P).flip (X'.hK.height x)).comp
    (weylParameter X.l (𝟙 M) X'.π))

private theorem integral_eq_twisted_sum (X X' : InducingParabolic D M)
    {m : ℕ} {v : Ad → ℂ} {ψ : Fin m → Ad → ℂ} {c : Fin m → Param X.P → ℂ}
    {s : Param X.P} {x : Ad}
    (h : X.hK.intertwiningOperator X'.hK X.iU X.l X'.iU (𝟙 M) X'.π 1 v s x =
      ∑ j, c j s * ψ j x) :
    X.hK.intertwiningIntegral X.iU (X'.iU ≫ X'.p) 1 v s x =
      (∑ j, c j s * ψ j x) * X'.hK.heightPower (weylParameter X.l (𝟙 M) X'.π s) x := by
  rw [← X.hK.parameterTwist_intertwiningOperator X'.hK X.iU X.l X'.iU (𝟙 M) X'.π 1 v s x,
    IsIwasawaCompact.parameterTwist, h]

/-- Continue a finite weighted integral comparison from a regular chamber.
Both the target twists and the extra exponential weights become one at zero. -/
theorem expansion_zero_of_integral_sum (X Y X' Y' : InducingParabolic D M)
    (e : Param X.P ≃ₗ[ℂ] Param Y.P) (v : Ad → ℂ)
    {k : ℕ} (u : Fin k → Ad → ℂ) (ell : Fin k → Param Y.P →ₗ[ℂ] ℂ)
    (x y : Ad) (z : ℂ)
    {m : ℕ} {ψ : Fin m → Ad → ℂ} {c : Fin m → Param X.P → ℂ} {Ω : Set (Param X.P)}
    {n : Fin k → ℕ} {ψ' : ∀ i, Fin (n i) → Ad → ℂ}
    {c' : ∀ i, Fin (n i) → Param Y.P → ℂ} {Ω' : Fin k → Set (Param Y.P)}
    (hX : X.Expansion X' v ψ c Ω) (hY : ∀ i, Y.Expansion Y' (u i) (ψ' i) (c' i) (Ω' i))
    (hreg : ∃ R : ℝ, ∀ s, X.r.IsRegularParameter X.hA X.hT R s →
      z * X.hK.intertwiningIntegral X.iU (X'.iU ≫ X'.p) 1 v s x =
        ∑ i, Complex.exp (ell i (e s)) *
          Y.hK.intertwiningIntegral Y.iU (Y'.iU ≫ Y'.p) 1 (u i) (e s) y ∧
      X.hK.intertwiningOperator X'.hK X.iU X.l X'.iU (𝟙 M) X'.π 1 v s x =
        ∑ j, c j s * ψ j x ∧
      ∀ i, Y.hK.intertwiningOperator Y'.hK Y.iU Y.l Y'.iU (𝟙 M) Y'.π 1 (u i) (e s) y =
        ∑ j, c' i j (e s) * ψ' i j y) :
    z * (∑ j, c j 0 * ψ j x) = ∑ i, ∑ j, c' i j 0 * ψ' i j y := by
  let : FiniteDimensional ℂ (Param X.P) := finiteDimensional_complexCharacterParameter X.r D.hG
  let f := fun s : Param X.P =>
    ((∑ j, c j s * ψ j x) * X'.hK.heightPower (weylParameter X.l (𝟙 M) X'.π s) x) * z
  let g := fun (i : Fin k) (s : Param X.P) =>
    ((∑ j, c' i j (e s) * ψ' i j y) *
      Y'.hK.heightPower (weylParameter Y.l (𝟙 M) Y'.π (e s)) y) * Complex.exp (ell i (e s))
  let U := fun i : Fin k => e ⁻¹' (⋂ _ : Fin (n i), Ω' i)
  have hf : IsMeromorphicInCoordinatesOn f (⋂ _ : Fin m, Ω) := by
    have hm := meromorphic_twisted_sum X X' ψ c hX.2.2.1 x
    exact hm.mul_const' hm.isOpenDenseInCoordinates z
  have hg (i : Fin k) : IsMeromorphicInCoordinatesOn (g i) (U i) :=
    ((meromorphic_twisted_sum Y Y' (ψ' i) (c' i) (hY i).2.2.1 y).mul_exp
      (ell i)).comp_linearEquiv e
  have hopen := isOpenDenseInCoordinates_iInter fun i => (hg i).isOpenDenseInCoordinates
  have hsum : IsMeromorphicInCoordinatesOn (fun s => ∑ i, g i s) (⋂ i, U i) :=
    isMeromorphicInCoordinatesOn_sum' Finset.univ hopen fun i _ =>
      (hg i).mono' hopen (iInter_subset U i)
  obtain ⟨R, hR⟩ := hreg
  have heq : EqOn f (fun s => ∑ i, g i s) ((⋂ _ : Fin m, Ω) ∩ ⋂ i, U i) := by
    apply X.r.eqOn_of_regularParameter X.hA X.hT D.hG hf hsum R
    intro s hs
    obtain ⟨hint, hx, hy⟩ := hR s hs
    unfold f g
    rw [← integral_eq_twisted_sum X X' hx, mul_comm _ z, hint]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_eq_twisted_sum Y Y' (hy i), mul_comm]
  have hz : (0 : Param X.P) ∈ (⋂ _ : Fin m, Ω) ∩ ⋂ i, U i := by
    refine ⟨mem_iInter.mpr fun _ => hX.2.1 ⟨0, map_zero _⟩, mem_iInter.mpr fun i => ?_⟩
    change e 0 ∈ ⋂ _ : Fin (n i), Ω' i
    rw [map_zero]
    exact mem_iInter.mpr fun _ => (hY i).2.1 ⟨0, map_zero _⟩
  simpa only [f, g, IsIwasawaCompact.heightPower, map_zero, LinearMap.zero_apply,
    Complex.exp_zero, mul_one, mul_comm _ z] using heq hz

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
