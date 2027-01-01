import Langlands.Stabilization.TwistedElliptic.MarkedCartan
import Langlands.Stabilization.StandardModel.MatrixClosureReductive
import Langlands.Stabilization.StandardModel.CentralToriCriterion
import Langlands.Stabilization.Coefficient.OuterProof

/-! # A Cartan for endoscopic dual groups sharing a marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Pointwise

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Elliptic Elliptic.DualRealization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient StandardModel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

section Closure

open MatrixClosure MvPolynomial

variable {n : ℕ} {H N : Subgroup (ComplexGL n)}

private theorem algebraic_closure (N : Subgroup (ComplexGL n)) :
    StandardModel.Algebraic (MatrixClosure.closure N) := by
  have he : (rep N).rationalMatrix.range = MatrixClosure.closure N := by
    ext g
    rw [← mem_pointsSubgroup_incl_iff, mem_pointsSubgroup]
    rfl
  rw [← he]
  exact algebraic_range (rep N) (isClosedSubgroup_incl N)

private theorem normal_closure {x g : ComplexGL n} (hx : x ∈ MatrixClosure.closure N)
    (hn : ∀ y ∈ N, g*y*g⁻¹ ∈ N) : g*x*g⁻¹ ∈ MatrixClosure.closure N := by
  apply algebraic_closure N
  intro p hp
  let F (ij : Fin n × Fin n) := conjEntryPoly g ij.1 ij.2
  have he (y : ComplexGL n) : eval (fun ij => y.val ij.1 ij.2) (bind₁ F p) =
      eval (fun ij => (g*y*g⁻¹).val ij.1 ij.2) p := by
    change aeval _ _ = aeval _ _
    rw [aeval_bind₁]
    congr 2
    funext ij
    exact eval_conjEntryPoly g y ij.1 ij.2
  rw [← he]
  exact eval_eq_zero_of_mem_closure hx _ fun y hy => (he y).trans (hp _ (le_closure N (hn y hy)))

private theorem unipotent_closure (hu : ∀ y ∈ N, IsNilpotent (y.val - 1))
    {x : ComplexGL n} (hx : x ∈ MatrixClosure.closure N) : IsNilpotent (x.val - 1) := by
  let k := Module.finrank ℂ (Fin n → ℂ)
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) := Matrix.of fun i j => X (i,j)
  have he (y : ComplexGL n) (i j : Fin n) :
      eval (fun ij => y.val ij.1 ij.2) (((M-1)^k) i j) = ((y.val - 1)^k) i j := by
    let e := eval (fun ij : Fin n × Fin n => y.val ij.1 ij.2)
    have hm : e.mapMatrix M = y.val := by
      ext i j
      change eval _ (X (i,j)) = _
      rw [eval_X]
    change (e.mapMatrix ((M-1)^k)) i j = _
    rw [map_pow, map_sub, map_one, hm]
  refine ⟨k, Matrix.ext fun i j => ?_⟩
  rw [← he]
  exact eval_eq_zero_of_mem_closure hx _ fun y hy => by
    rw [he, show (y.val - 1)^k = 0 from UnipotentTangent.uniform (hu y hy), Matrix.zero_apply]

/-- The algebraic connected radical test also excludes abstract normal
unipotent subgroups of the matrix group. -/
theorem trivial_normal_unipotent (hr : Reductive H) (N : Subgroup H) (hn : N.Normal)
    (hu : ∀ x ∈ N, IsNilpotent ((x : ComplexGL n).val - 1)) : N = ⊥ := by
  let R := N.map H.subtype
  have hR : R ≤ H := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have huR : ∀ y ∈ R, IsNilpotent (y.val - 1) := by rintro _ ⟨y,hy,rfl⟩; exact hu y hy
  have hnc (g : ComplexGL n) (hg : g ∈ H) (x : ComplexGL n) (hx : x ∈ R) : g*x*g⁻¹ ∈ R := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨_, hn.conj_mem y hy ⟨g,hg⟩,rfl⟩
  have hc : MatrixClosure.closure R ≤ H := by
    exact fun x hx => hr.1 x (fun p hp => eval_eq_zero_of_mem_closure hx p (fun y hy => hp y (hR hy)))
  have ha := algebraic_closure R
  have he : neutral (MatrixClosure.closure R) = MatrixClosure.closure R :=
    le_antisymm (SigmaRecursion.neutral_le_self _) fun _ hx =>
      ProjectionDeterminants.unipotent_neutral ha hx (unipotent_closure huR hx)
  have hbot := hr.2 _ hc ha he (fun g hg _ hx => normal_closure hx (hnc g hg))
    (fun _ hx => unipotent_closure huR hx)
  apply eq_bot_iff.mpr
  intro x hx
  have hm : x.val ∈ MatrixClosure.closure R := le_closure R ⟨x,hx,rfl⟩
  rw [hbot, Subgroup.mem_bot] at hm
  exact Subgroup.mem_bot.mpr (Subtype.ext hm)

end Closure

namespace MatrixPairing

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b a : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (D : EndoscopicDatum B a)

/-- Cartan properties at the specified marking for a second dual group. -/
structure CartanAt : Prop where
  le : P.mark.range ≤ D.dual
  adjust : ∀ x ∈ Subgroup.normalizer (D.dual : Set (ComplexGL B.n)), ∃ y ∈ D.dual,
    y * x ∈ Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))
  inner : ∀ x ∈ Subgroup.normalizer (D.dual : Set (ComplexGL B.n)),
    x ∈ Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n)) →
    ∃ y ∈ D.dual, ∀ g ∈ D.dual, x * g * x⁻¹ = y * g * y⁻¹

theorem cartanAt (hr : Reductive D.dual)
    (hs : D.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) = P.mark.range) :
    P.CartanAt D := by
  have hc : IsConnected (D.dual : Set (ComplexGL B.n)) := by
    refine ⟨⟨1,D.dual.one_mem⟩,?_⟩
    change IsPreconnected {g | MonoidHom.inl (ComplexGL B.n) W g ∈ D.group}
    rw [D.dual_eq]
    exact isPreconnected_connectedComponentIn
  have hl : P.mark.range ≤ D.dual := hs.ge.trans inf_le_left
  obtain ⟨hf, hn⟩ := A.H.isSplitTorus.free_finite_cocharacterLattice
  obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  refine ⟨hl, ?_, ?_⟩
  · intro x hx
    have hS : IsMaximalMatrixTorus D.dual (conjEmbed x P.mark).range :=
      isMaximalMatrixTorus_of_centralizer
        (isMatrixTorus_range (Module.finBasis ℤ (cocharacterLattice A.Mark)) _ _ w
          (conjEmbed_diag x P.mark p w hp))
        (conjEmbed_centralizer x P.mark (Subgroup.mem_normalizer_iff.mp hx) hs)
    obtain ⟨y,hy,hyS⟩ := matrixMaximalTorusConjugacy D.dual hr.1 hc _ _ hS
      (isMaximalMatrixTorus_of_centralizer P.maximal.1 hs)
    refine ⟨y,hy,Subgroup.mem_normalizer_iff.mpr fun g => ?_⟩
    rw [show y * x * g * (y * x)⁻¹ = y * (x * g * x⁻¹) * y⁻¹ by group, ← hyS]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,conjEmbed_apply _ _ _⟩
    · rintro ⟨z,hz⟩
      rw [conjEmbed_apply] at hz
      exact ⟨z, mul_left_cancel (mul_right_cancel hz)⟩
  · intro x hx hcent
    have hd : ∀ s ∈ P.mark.range, ∃ d : Fin B.n → ℂ, (p * s * p⁻¹).val = Matrix.diagonal d := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_,hp z⟩
    let R : MatrixLGroup W := ⟨B.n, D.group, hc⟩
    obtain ⟨t,ht,heq⟩ := Langlands.Group.matrixTorusFixingInner B.n D.dual P.mark.range
      (Endoscopy.Data.isPolynomiallyDefined_dual (L := R) hr.1) hc (trivial_normal_unipotent hr) hl
      (MatrixClosure.isConnected_of_isMatrixTorus P.maximal.1) ⟨p,hd⟩ hs x
      (fun g => (Subgroup.mem_normalizer_iff.mp hx g).symm)
      (fun s h => (Subgroup.mem_centralizer_iff.mp hcent s h).symm)
    exact ⟨t,hl ht,heq⟩

theorem CartanAt.diagonal {P : MatrixPairing A.E.torus A.M.group U} {D : EndoscopicDatum B a}
    (h : P.CartanAt D) : HasDiagonalCartan D.dual := by
  obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  refine ⟨_,h.le,⟨p,?_⟩,h.adjust,h.inner⟩
  rintro _ ⟨z,rfl⟩
  rw [hp]
  exact Matrix.isDiag_diagonal _

theorem CartanAt.finite_out {P : MatrixPairing A.E.torus A.M.group U} {D : EndoscopicDatum B a}
    (h : P.CartanAt D) : Finite D.Out := (outerFinite D h.diagonal).1

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
