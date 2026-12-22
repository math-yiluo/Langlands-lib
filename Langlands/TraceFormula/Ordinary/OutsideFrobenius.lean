import Langlands.TraceFormula.Ordinary.OutsideConvergence

/-! # A common half-plane for all adjoint weights of a Satake family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.LocalFactor
open scoped CategoryTheory.MonObj Topology Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace Adjoint
variable {W : Type*} [Group W] {R : TwistedMatrixLGroup W}

theorem norm_eigenvalue (A : AdjointTest R) {w : W} {g : ComplexGL R.n}
    (hg : (g,w) ∈ R.group) {z : ℂ} (hz : (action A g hg).HasEigenvalue z) :
    ‖z‖ ≤ ‖g.val‖ * ‖(g⁻¹).val‖ := by
  obtain ⟨X, hx⟩ := hz.exists_hasEigenvector
  have he : g.val * (X.val * (g⁻¹).val) = z • X.val := congrArg Subtype.val hx.apply_eq_smul
  have hn : 0 < ‖X.val‖ := norm_pos_iff.mpr fun h => hx.2 (Subtype.ext h)
  apply le_of_mul_le_mul_right _ hn
  rw [← norm_smul, ← he]
  calc
    _ ≤ ‖g.val‖ * ‖X.val * (g⁻¹).val‖ := norm_mul_le _ _
    _ ≤ ‖g.val‖ * (‖X.val‖ * ‖(g⁻¹).val‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

theorem rank_le (A : AdjointTest R) : Module.finrank ℂ A.space ≤ R.n * R.n := by
  refine A.space.finrank_le.trans_eq ?_
  simp [Langlands.Stabilization.Local.WeightedCharacters.Mat, Module.finrank_matrix]

end Adjoint

namespace Satake
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}
  {n : ℕ} {k : ℝ}

/-- A common dimension bound and a representative of each conjugacy class whose
matrix norm times the norm of its inverse grows at most as a power of the place norm. -/
def Moderate (p : U.Family V) (n : ℕ) (k : ℝ) : Prop :=
  ∀ v : FinitePlace F, ∀ hv : v ∉ V, (U.L v).n ≤ n ∧
    ∃ x : FrobeniusLift (U.L v).toMatrixLGroup, Quotient.mk _ x = p.value v hv ∧
      ‖x.val.val‖ * ‖(x.val⁻¹).val‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ k

theorem Moderate.restrict (hm : Moderate p n k) (h : V ⊆ T) : Moderate (p.restrict h) n k :=
  fun v hv => hm v (fun hv' => hv (h hv'))

theorem Moderate.spectrum (hm : Moderate p n k) (D : Weight U) :
    BoundedSpectrum (V : Set (FinitePlace F))ᶜ (block D p) (n * n) k := by
  intro v
  obtain ⟨hn, x, hx, hb⟩ := hm v.val v.property
  let A := D.test v.val (fun h => v.property (p.good h))
  refine ⟨rfl, ?_⟩
  rw [block_poly D p v.property, ← hx]
  refine eulerPolynomial_factors (Adjoint.action A x.val x.property.1)
    ((Adjoint.rank_le A).trans (Nat.mul_le_mul hn hn))
    (Real.rpow_nonneg (zero_lt_one.trans (block D p v.val).hq).le _) ?_
  exact fun z hz => (Adjoint.norm_eigenvalue A x.property.1 hz).trans hb

/-- The partial product evaluated on a Satake family. -/
def product (D : Weight U) (p : U.Family V) : ℂ → ℂ :=
  eulerProduct (V : Set (FinitePlace F))ᶜ (block D p)

theorem Moderate.converges (hm : Moderate p n k) (D : Weight U) {s : ℂ} (hs : 1 + k < s.re) :
    HasProd (fun v : Outside V => (block D p v.val).factor s 0) (product D p s) ∧
      product D p s ≠ 0 := (hm.spectrum D).converges s hs

theorem Moderate.hasEulerProduct (hm : Moderate p n k) (D : Weight U) :
    HasEulerProduct (V : Set (FinitePlace F))ᶜ (block D p) (product D p) :=
  (hm.spectrum D).hasEulerProduct

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
