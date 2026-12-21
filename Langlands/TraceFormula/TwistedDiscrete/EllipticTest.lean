import Langlands.TraceFormula.TwistedDiscrete.TwistedOrbit
import Langlands.Global.AdelicTestFunctionCompactAverage

/-! # Sums of squares on adelic tests and twisted matrix coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open SelectedFourier

universe v

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)

/-- The domain of test differentiation. -/
abbrev CompactTest (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :=
  {f : AdelicGroupPoints F G → ℂ // IsAdelicTestFunction F G f}

theorem CompactTest.integrable (f : CompactTest F G) : Integrable f.val μ :=
  f.property.1.1.integrable_of_hasCompactSupport f.property.2.1

variable (hs : SmoothOfRelativeDimension d G.X.hom)

/-- Differentiate one kernel in the convention of right convolution. -/
def kernelD (X : smoothModel F d) (f : CompactTest F G) : CompactTest F G :=
  ⟨rightConvolutionKernelDerivative hs X f.val,
    (rightConvolutionKernelDerivative_isTestFunction hs X f.property).1⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem test_sub {f g : H → ℂ} (hf : IsAdelicTestFunction F G f)
    (hg : IsAdelicTestFunction F G g) : IsAdelicTestFunction F G (fun a => f a - g a) := by
  obtain ⟨⟨hfc, hfs, Lf, hLf, hLfi⟩, hfsupp, Uf, hUf, hUfi⟩ := hf
  obtain ⟨⟨hgc, hgs, Lg, hLg, hLgi⟩, hgsupp, Ug, hUg, hUgi⟩ := hg
  refine ⟨⟨hfc.sub hgc, fun b => Submodule.sub_mem _ (hfs b) (hgs b), Lf ⊓ Lg,
    hLf.inter hLg, fun l hl x => ?_⟩, hfsupp.sub hgsupp, Uf ⊓ Ug, hUf.inter hUg,
    fun l hl x => ?_⟩
  · change f _ - g _ = f x - g x
    rw [hLfi l hl.1, hLgi l hl.2]
  · change f _ - g _ = f x - g x
    rw [hUfi l hl.1, hUgi l hl.2]

variable {Idx : Type*} [Fintype Idx] (X : Idx → smoothModel F d)

/-- The test operator corresponding to `1 - ∑ Xᵢ²`. -/
def ellipticTest (f : CompactTest F G) : CompactTest F G :=
  ⟨fun a => f.val a - ∑ i, (kernelD hs (X i) (kernelD hs (X i) f)).val a,
    test_sub f.property (isAdelicTestFunction_finset_sum Finset.univ
      (fun i => (kernelD hs (X i) (kernelD hs (X i) f)).val) (fun i _ =>
        (kernelD hs (X i) (kernelD hs (X i) f)).property))⟩

/-- Evaluate the same differential operator on an infinite orbit at the identity. -/
def ellipticValue (c : H∞ → ℂ) : ℂ :=
  c 1 - ∑ i, orbitD hs (X i) (orbitD hs (X i) c) 1

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  {χ : AdelicGroupPoints F G →* Circle}
  (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) Measure.haar) (z : ℂ)

/-- The scalar eigenvalue relation on a row of the twisted representation.
The vector in the first slot is fixed. -/
def Eigenrow (ρ : Representation ℂ H E) (χ : H →* Circle) (y : E) (s : ℂ) : Prop :=
  ∀ v : E, ellipticValue hs X (twistedOrbit ρ χ y v) = s * inner ℂ y v

private theorem shiftedAction_ellipticTest (f : CompactTest F G) (v : E) :
    shiftedAction hρ hm hχ z (ellipticTest hs X f).integrable v =
      shiftedAction hρ hm hχ z f.integrable v -
      ∑ i, shiftedAction hρ hm hχ z (kernelD hs (X i) (kernelD hs (X i) f)).integrable v := by
  let I := fun (g : CompactTest F G) (a : H) => shift χ z g.val a • ρ a v
  let D := fun i => kernelD hs (X i) (kernelD hs (X i) f)
  have hi (g : CompactTest F G) : Integrable (I g) μ :=
    isometricActionIntegrand_integrable μ (boundedAction ρ hρ) (norm_boundedAction hρ)
      (aestronglyMeasurable_boundedAction μ hρ hm) _ (integrable_shift z hχ g.integrable) v
  have hD : ∀ i ∈ Finset.univ, Integrable (I (D i)) μ := fun i _ => hi _
  simp only [shiftedAction, integratedOperator_apply]
  change (∫ a, I (ellipticTest hs X f) a ∂μ) =
    (∫ a, I f a ∂μ) - ∑ i, ∫ a, I (D i) a ∂μ
  rw [← integral_finsetSum _ (f := fun i => I (D i)) hD,
    ← integral_sub (hi f) (integrable_finsetSum _ (f := fun i => I (D i)) hD)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [I, ellipticTest, D, shift, mul_sub, Finset.mul_sum, sub_smul, Finset.sum_smul]

omit [LocallyOfFiniteType G.X.hom] [CompleteSpace E] in
theorem twistedOrbit_one (ρ : Representation ℂ H E) (χ : H →* Circle) (y v : E) :
    twistedOrbit ρ χ y v 1 = inner ℂ y v := by
  rw [twistedOrbit, map_one, map_one, map_one]
  simp

/-- Applying the elliptic test to a vector computes the elliptic value of its
shifted matrix coefficient. -/
theorem inner_shiftedAction_ellipticTest (f : CompactTest F G) (y v : E) :
    inner ℂ y (shiftedAction hρ hm hχ z (ellipticTest hs X f).integrable v) =
      ellipticValue hs X (twistedOrbit ρ χ y (shiftedAction hρ hm hχ z f.integrable v)) := by
  rw [shiftedAction_ellipticTest, inner_sub_right, inner_sum, ellipticValue, twistedOrbit_one]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have step (g : CompactTest F G) :
      orbitD hs (X i) (twistedOrbit ρ χ y (shiftedAction hρ hm hχ z g.integrable v)) =
      twistedOrbit ρ χ y (shiftedAction hρ hm hχ z (kernelD hs (X i) g).integrable v) :=
    orbitD_shiftedAction hρ hm hχ z hs (X i) g.property y v
  rw [step f, step (kernelD hs (X i) f), twistedOrbit_one]

/-- Transfer a row eigenvalue without requiring an equivariance relation for the
operator on the right of the shifted action. -/
theorem Eigenrow.inner_ellipticTest {y : E} {s : ℂ} (h : Eigenrow hs X ρ χ y s)
    (f : CompactTest F G) (v : E) :
    inner ℂ y (shiftedAction hρ hm hχ z (ellipticTest hs X f).integrable v) =
      s * inner ℂ y (shiftedAction hρ hm hχ z f.integrable v) := by
  rw [inner_shiftedAction_ellipticTest]
  exact h _

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
