import Langlands.TraceFormula.GeometricKernel.ConjugationWeight
import Langlands.TraceFormula.GeometricKernel.FixedShift
import Langlands.TraceFormula.TwistedParabolic.OrbitVolume
import Langlands.Analysis.PolynomialExponentialArithmetic

/-! # The displacement polynomial for the geometric kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Analysis.PolyExpLimit

theorem homPol_comp_linear {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : W →ₗ[ℝ] V) {n : ℕ} {p : V → ℂ}
    (hp : p ∈ homPol V n) : p ∘ L ∈ homPol W n := by
  let pull : (V → ℂ) →ₗ[ℂ] (W → ℂ) := LinearMap.funLeft ℂ ℂ L
  apply (show homPol V n ≤ (homPol W n).comap pull from ?_) hp
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ℓ, rfl⟩
  exact Submodule.subset_span ⟨fun j => (ℓ j).comp L, rfl⟩

end Langlands.Analysis.PolyExpLimit

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones Analysis.PolyExpLimit

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Y" => Relative b.perm
local notation "p₀" => splitProjection D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "dy" => orbitVolume D b
local notation "Γ₀" => gamma D.reductive D.maximal D.generic D.reflections b
local notation "w₀" => conjugationWeight D b

/-- Top-interval Gamma volume as a polynomial in a displacement of the
unprojected truncation parameter, with the same measure as `conjugationWeight`. -/
def displacementWeight (J : Index b.perm) (X : V D.torus) : ℂ :=
  gammaVolume D.reductive D.maximal D.reflections b J (dy J) (L₀ J X)

local notation "W" => displacementWeight D b

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem displacementWeight_mem_homPol (J : Index b.perm) :
    W J ∈ homPol (V D.torus) (exponent b.perm J) :=
  homPol_comp_linear (L₀ J) (gammaVolume_mem_homPol D.reductive D.maximal D.generic
    D.reflections b J (dy J))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem displacementWeight_smul (J : Index b.perm) (r : ℝ) (X : V D.torus) :
    W J (r • X) = (r : ℂ) ^ exponent b.perm J * W J X :=
  homPol_smul (D.displacementWeight_mem_homPol b J) r X

omit [IsAffine G.X.left] in
theorem displacementWeight_add_central (J : Index b.perm) (X Z : V D.torus)
    (hz : ∀ a, D.chamber.root a Z = 0) : W J (X + Z) = W J X := by
  have he : L₀ J Z = 0 := LinearMap.mem_ker.mp
    (project_zero D.reductive D.maximal D.generic D.reflections b J (Submodule.mem_sup_right
      ((mem_rootAnnihilator _ _).mpr fun a ha => hz ⟨a,ha⟩)))
  rw [displacementWeight, map_add, he, add_zero]
  rfl

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem displacementWeight_sub_mem (J : Index b.perm) (t : V D.torus) :
    (fun X => W J (X - t)) ∈ polynomialFunctions (V D.torus) (Nat.card (Orbit b.perm)) := by
  let := orbitFintype D.reductive D.maximal b
  simp only [sub_eq_add_neg]
  have hd : exponent b.perm J ≤ Nat.card (Orbit b.perm) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact Analysis.polynomialFunctions_comp_add (-t) (pol_mono hd
    (homPol_le_pol _ (D.displacementWeight_mem_homPol b J)))

set_option maxHeartbeats 800000 in
theorem conjugationWeight_eq_displacementWeight (J : Index b.perm) (z : A) (k : D.K) :
    w₀ J z k = W J (-(ht (k.val * z))) := by
  unfold conjugationWeight displacementWeight gammaVolume Analysis.ConeIntegral.signedVolume
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [orbitGamma, splitGamma]
  rw [sub_zero, gamma_eq_gammaProd]
  have he : L₀ J (D.splitHeight b J (D.splitSection b J y)) = y :=
    D.splitProjection_section b J y
  rw [he]

theorem displacementWeight_top (X : V D.torus) : W Set.univ X = 1 := by
  rw [← D.conjugationWeight_top b 1 1, D.conjugationWeight_eq_displacementWeight]
  unfold displacementWeight
  congr 1
  funext o
  exact (o.property (Set.mem_univ _)).elim

/-- Inserting a fixed split point between the compact factor and the
translation realizes the sum of the height shift and the parameter shift. -/
theorem project_shifted_height (J : Index b.perm) (X : V D.torus) (z : A) :
    L₀ J (-(ht (D.fixedShift b J (-(L₀ J X)) * z))) = L₀ J (X - ht z) := by
  rw [D.height_fixedShift_mul, map_neg, map_add, map_sub]
  have he : L₀ J (D.fixedLift b J (-(L₀ J X))).val = -(L₀ J X) :=
    (D.fixedLift b J).symm_apply_apply _
  rw [he, neg_add, neg_neg, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
theorem shifted_conjugationWeight (J : Index b.perm) (X : V D.torus) (z : A) (k : D.K) :
    w₀ J (k.val⁻¹ * (D.fixedShift b J (-(L₀ J X)) * (k.val * z))) k = W J (X - ht (k.val * z)) := by
  rw [D.conjugationWeight_eq_displacementWeight, mul_inv_cancel_left,
    displacementWeight, D.project_shifted_height]
  rfl

set_option maxHeartbeats 800000 in
/-- Integrating the displaced cutoff removes the base point and the moving
split coordinate. Both statements use the original orbit measure. -/
theorem integral_displacedGamma (J : Index b.perm) (t X : V D.torus)
    (v : LinearMap.ker (p₀ J)) (z : A) (k : D.K) :
    let f := fun y : Y J => (Γ₀ (D.splitHeight b J (D.splitEquiv b J (y,v)) - t)
      (X - ht (k.val * z)) J Set.univ : ℂ)
    Integrable f (dy J) ∧ (∫ y, f y ∂(dy J)) = W J (X - ht (k.val * z)) := by
  intro f
  let a := k.val⁻¹ * (D.fixedShift b J (-(L₀ J X)) * (k.val * z))
  have he : f = fun y : Y J => (D.splitGamma b J t a (D.splitEquiv b J (y,v)) k : ℂ) := by
    funext y
    dsimp only [f, splitGamma, a]
    rw [mul_inv_cancel_left]
    congr 1
    apply gamma_congr _ _ _ _ _ _ rfl
    rw [map_sub, map_sub _ _ (-_), D.project_shifted_height]
  rw [he, ← D.shifted_conjugationWeight b J X z k]
  exact D.integral_splitGamma b J t a v k

end Langlands.TraceFormula.Ordinary.Truncation.Data
