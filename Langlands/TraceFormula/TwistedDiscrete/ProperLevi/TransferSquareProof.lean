import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareCompact
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareComparison
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareReduction
import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackProof

/-! # The transfer square for standard operators at zero -/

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

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem value (θ : Ad ≃* Ad) (ω ξ : Ad →* Circle) (d t : Ad) (v : Ad → ℂ) (y : Ad) :
    transferValue θ ω ξ d (t * d) v y = (ξ t : ℂ) *
      transportSection (adjoint θ d) ((ξ * ω) / ξ.comp (adjoint θ d).toMonoidHom) v (y * t) := by
  let a := adjoint θ d
  let χ := (ξ * ω) / ξ.comp a.toMonoidHom
  have hχ (x : Ad) : χ x = (ξ x * ω x) / ξ (a x) := rfl
  have hp : point θ d (t * d) y = a.symm (y * t) := by
    apply a.injective
    rw [MulEquiv.apply_symm_apply]
    unfold a point
    rw [adjoint_apply, MulEquiv.apply_symm_apply]
    group
  change _ = (ξ t : ℂ) * ((χ (a.symm (y * t)) : ℂ) * v (a.symm (y * t)))
  rw [transferValue, hp, hχ, a.apply_symm_apply, map_mul ξ y t, Circle.coe_div,
    Circle.coe_mul, Circle.coe_mul]
  field_simp [Circle.coe_ne_zero]

set_option maxHeartbeats 1800000 in
theorem comparison (θ : Ad ≃* Ad) (d : Ad) (H : X.Transport Y (adjoint θ d))
    (H' : X'.Transport Y' (adjoint θ d)) (hY : Y.Compatible Y') (ω ξ : Ad →* Circle)
    (hω' : ∀ x ∈ parabolicQuotientSubgroup F X'.p X'.iU X'.l, ω x = 1)
    (hr : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, ω x = 1)
    (cω : Continuous ω) (cξ : Continuous ξ) (hξ : ∀ x ∈ normOneSubgroup F G, ξ x = 1)
    (law : ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (adjoint θ d z) = ξ z * ω z) :
    ExpansionComparison X Y X' Y' θ ω ξ d := by
  intro v hv
  let a := adjoint θ d
  let χ := (ξ * ω) / ξ.comp a.toMonoidHom
  obtain ⟨hc, hrat, hrad⟩ := character H H' ω ξ hω' hr cω cξ hξ law
  obtain ⟨hL, hmax⟩ := imageCompact H
  have hW := form H inducingFormPullback hL χ hc hrat v hv
  obtain ⟨t, k, u, ell, hu, ht⟩ := compactChange Y _ hL hmax _ hW
  let V := transferValue θ ω ξ d (t * d) v
  have hvsum (g : Ad) : V g = (ξ t : ℂ) * ∑ i, u i g := by
    have he := ht 0 g
    simp only [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower, map_zero,
      LinearMap.zero_apply, Complex.exp_zero, mul_one, one_mul] at he
    exact (value θ ω ξ d t v g).trans (congrArg ((ξ t : ℂ) * ·) he)
  have hV : Y.IsForm V := by
    let S := squareIntegrableInducedForms Y.p Y.l Y.hK.isCompact D.rho D.hsmooth D.hcalc Y.iU
    have h : V = (ξ t : ℂ) • ∑ i, u i := by
      funext g
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hvsum g
    rw [h]
    exact S.smul_mem _ (S.sum_mem fun i _ => hu i)
  refine ⟨t * d, hV, ?_⟩
  intro m n ψ φ c b Ω U ex ev
  choose len f coeff dom ey using fun i => hY.expansion (u i) (hu i)
  funext y
  let x := a.symm (y * t)
  have hsum := sum_zero hY hV hu y (ξ t : ℂ)⁻¹
    (fun g => by rw [hvsum, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]) ev ey
  have ht' (s : ComplexCharacterParameter F Y.P) (r : Ad)
      (h : r ∈ parabolicUnipotentImage F X'.p X'.iU) :
      (χ x : ℂ) * X.hK.parameterTwist v (parameterRestrict H.parabolic.hom s) (r * x) =
        ∑ i, Complex.exp (ell i s) * Y.hK.parameterTwist (u i) s (a r * y) := by
    have hχ : χ r = 1 := hrad r h
    have ha : a (r * x) = a r * y * t := by
      rw [map_mul, show a x = _ from a.apply_symm_apply (y * t), mul_assoc]
    rw [← ht, ← ha, twist H hL, map_mul χ, hχ, one_mul]
  have hcomp := compare_zero H H' hY hv hu ell x y (χ x : ℂ) ex ey ht'
  rw [value]
  change (ξ t : ℂ) * ((χ x : ℂ) * ∑ j, c j 0 * ψ j x) = ∑ j, b j 0 * φ j y
  rw [hcomp, ← hsum, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

/-- Transfer commutes with the change of parabolic at parameter zero. -/
theorem transferSquare : TransferSquareStatement := by
  apply transferSquare_of_expansionComparison
  intro F _ _ G _ _ _ D M _ _ X Y X' Y' θ d H H' _ hY ω ξ _ hω' hr cω cξ hξ law
  exact TransferSquare.comparison θ d H H' hY ω ξ hω' hr cω cξ hξ law

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
