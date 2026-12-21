import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareContinuation
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Global.LocalWavePacketParabolicIsoTransport

/-! # Comparing the values at zero from a finite identity on twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y X' Y' : InducingParabolic D M}

local notation "Ad" => AdelicGroupPoints F G

local notation "Param" => ComplexCharacterParameter F

private theorem common_bound (Z : InducingParabolic D M) {k : ℕ}
    {C : Fin k → Param Z.P → Prop}
    (h : ∀ i, ∃ R : ℝ, ∀ s, Z.r.IsRegularParameter Z.hA Z.hT R s → C i s) :
    ∃ R : ℝ, ∀ s, Z.r.IsRegularParameter Z.hA Z.hT R s → ∀ i, C i s := by
  choose R hR using h
  refine ⟨∑ i, max (R i) 0, fun s hs i => hR i s fun α hα => ?_⟩
  apply lt_of_le_of_lt _ (hs α hα)
  exact (le_max_left (R i) 0).trans
    (Finset.single_le_sum (f := fun j => max (R j) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ i))

set_option maxHeartbeats 1200000 in
/-- A finite twist formula along the integration radical gives an identity for
all the expansions at zero. -/
theorem compare_zero {tauA : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    (H : X.Transport Y tauA) (H' : X'.Transport Y' tauA) (hY : Y.Compatible Y')
    {v : Ad → ℂ} (hv : X.IsForm v)
    {k : ℕ} {u : Fin k → Ad → ℂ} (hu : ∀ i, Y.IsForm (u i))
    (ell : Fin k → Param Y.P →ₗ[ℂ] ℂ) (x y : Ad) (z : ℂ)
    {m : ℕ} {ψ : Fin m → Ad → ℂ} {c : Fin m → Param X.P → ℂ} {Ω : Set (Param X.P)}
    {n : Fin k → ℕ} {ψ' : ∀ i, Fin (n i) → Ad → ℂ}
    {c' : ∀ i, Fin (n i) → Param Y.P → ℂ} {Ω' : Fin k → Set (Param Y.P)}
    (ex : X.Expansion X' v ψ c Ω) (ey : ∀ i, Y.Expansion Y' (u i) (ψ' i) (c' i) (Ω' i))
    (h : ∀ s r, r ∈ parabolicUnipotentImage F X'.p X'.iU →
      z * X.hK.parameterTwist v (parameterRestrict H.parabolic.hom s) (r * x) =
        ∑ i, Complex.exp (ell i s) * Y.hK.parameterTwist (u i) s (tauA r * y)) :
    z * (∑ j, c j 0 * ψ j x) = ∑ i, ∑ j, c' i j 0 * ψ' i j y := by
  let e := (parameterRestrictIsoEquiv H.parabolic).symm
  have he (s : Param X.P) : parameterRestrict H.parabolic.hom (e s) = s :=
    (parameterRestrictIsoEquiv H.parabolic).apply_symm_apply s
  apply expansion_zero_of_integral_sum X Y X' Y' e v u ell x y z ex ey
  obtain ⟨A, hA⟩ := ex.2.2.2
  obtain ⟨B, hB⟩ := common_bound Y (fun i => (ey i).2.2.2)
  obtain ⟨C, hC⟩ := common_bound Y (fun i : Fin k =>
    intertwiningIntegrability F G Y.P M Y.U Y'.P M Y'.U Y.A Y.p Y.iU Y.l Y.a Y.r Y.hA Y.hT
      Y'.p Y'.iU Y'.l 1 (𝟙 M) D.hG Y.hUR Y'.r.isCompatible.parabolic Y'.hUR
      Y'.r.isCompatible.levi Y'.hMul hY.weyl D.K Y.hK D.rho D.hsmooth D.hcalc (u i)
      D.hmax D.hrho (hu i).1)
  obtain ⟨R, hR⟩ := regular H (max B C)
  refine ⟨max A R, fun s hs => ?_⟩
  have ht := hR (e s) (by rw [he]; exact fun α hα => (le_max_right _ _).trans_lt (hs α hα))
  refine ⟨?_, hA s (fun α hα => (le_max_left _ _).trans_lt (hs α hα)) x,
    fun i => hB (e s) (fun α hα => (le_max_left _ _).trans_lt (ht α hα)) i y⟩
  apply integral H H' hv u hu s (e s) (fun i => Complex.exp (ell i (e s))) x y z
  · simpa only [he] using h (e s)
  · exact fun i => hC (e s) (fun α hα => (le_max_right _ _).trans_lt (ht α hα)) i y

private def identityTransport (Z : InducingParabolic D M) (h : Z.Compatible Z) :
    Z.Transport Z (MulEquiv.refl Ad) where
  compatible := h
  ambient := Iso.refl _
  parabolic := Iso.refl _
  levi := Iso.refl _
  radical := Iso.refl _
  adelic := fun g => by
    change g ≫ 𝟙 G.X = g
    exact Category.comp_id _
  mapP := by simp
  mapM := by simp
  mapU := by simp

/-- A constant multiple of a finite sum has the corresponding value at zero,
regardless of which expansion of the sum is supplied. -/
theorem sum_zero (hY : Y.Compatible Y') {v : Ad → ℂ} (hv : Y.IsForm v)
    {k : ℕ} {u : Fin k → Ad → ℂ} (hu : ∀ i, Y.IsForm (u i))
    (y : Ad) (z : ℂ) (heq : ∀ g, z * v g = ∑ i, u i g)
    {m : ℕ} {ψ : Fin m → Ad → ℂ} {c : Fin m → Param Y.P → ℂ} {Ω : Set (Param Y.P)}
    {n : Fin k → ℕ} {ψ' : ∀ i, Fin (n i) → Ad → ℂ}
    {c' : ∀ i, Fin (n i) → Param Y.P → ℂ} {Ω' : Fin k → Set (Param Y.P)}
    (ex : Y.Expansion Y' v ψ c Ω) (ey : ∀ i, Y.Expansion Y' (u i) (ψ' i) (c' i) (Ω' i)) :
    z * (∑ j, c j 0 * ψ j y) = ∑ i, ∑ j, c' i j 0 * ψ' i j y := by
  apply compare_zero (identityTransport Y (hY.trans hY.symm))
    (identityTransport Y' (hY.symm.trans hY)) hY hv hu (fun _ => 0) y y z ex ey
  intro s r _
  change z * Y.hK.parameterTwist v (parameterRestrict (𝟙 Y.P) s) (r * y) =
    ∑ i, Complex.exp 0 * Y.hK.parameterTwist (u i) s (r * y)
  simp only [parameterRestrict_id_apply, Complex.exp_zero, one_mul, IsIwasawaCompact.parameterTwist]
  rw [← mul_assoc, heq, Finset.sum_mul]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare
