import Langlands.Stabilization.TwistedElliptic.MarkedNormalizer
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.Group.MatrixTorusFixingInnerProof
import Langlands.Endoscopy.Data.OutProof

/-! # Conjugating the marked Cartan and recovering the torus isomorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup Elliptic Elliptic.DualRealization StandardModel
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Multiplicative

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b} {V : EndoscopicDatum B b'}
  {A A' : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)
  (Q : MatrixPairing A'.E.torus A'.M.group V)

private theorem split (A : EllipticEndoscopy L) : IsSplitTorus A.Mark.toGrp :=
  A.H.isSplitTorus

private theorem cent :
    U.dual ⊓ Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n)) = P.mark.range := by
  have h := (P.target.model.isDual A.markedChoice).2.2.2.1
  rw [P.target.dual_eq] at h
  exact h

theorem maximal : IsMaximalMatrixTorus U.dual P.mark.range := by
  obtain ⟨hf, hn⟩ := (split A).free_finite_cocharacterLattice
  obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  apply isMaximalMatrixTorus_of_centralizer _ P.cent
  exact isMatrixTorus_range (Module.finBasis ℤ (cocharacterLattice A.Mark)) P.mark p w hp

/-- Conjugation by `x` transports the two marked dual embeddings by the
isomorphism `e` of the geometric tori. -/
def Aligns (e : A.Mark ≅ A'.Mark) (x : ComplexGL B.n) : Prop :=
  ∀ z, x * P.mark (dualPullback A.markedChoice A'.markedChoice e.hom z) * x⁻¹ = Q.mark z

private theorem pull_id (z : TorusDualPoints A.markedChoice) :
    dualPullback A.markedChoice A.markedChoice (𝟙 A.Mark) z = z := dualPullback_id _ _

theorem aligns_iff (e : A.Mark ≅ A'.Mark) (x : ComplexGL B.n) :
    P.Aligns Q e x ↔ ∀ z, x * P.mark z * x⁻¹ =
      Q.mark (dualPullback A'.markedChoice A.markedChoice e.inv z) := by
  constructor
  · intro h z
    have h' := h (dualPullback A'.markedChoice A.markedChoice e.inv z)
    rw [dualPullback_comp, e.hom_inv_id, pull_id] at h'
    exact h'
  · intro h z
    rw [h, dualPullback_comp, e.inv_hom_id, pull_id]

theorem aligns_iff_range (x : ComplexGL B.n) :
    (∃ e, P.Aligns Q e x) ↔ ∀ g, g ∈ P.mark.range ↔ x * g * x⁻¹ ∈ Q.mark.range := by
  constructor
  · rintro ⟨e,he⟩ g
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_, ((P.aligns_iff Q e x).mp he z).symm⟩
    · rintro ⟨z,hz⟩
      have h := (he z).trans hz
      exact ⟨_, mul_left_cancel (mul_right_cancel h)⟩
  · intro hx
    have h := P.target.model.isDual A.markedChoice
    have h' := Q.target.model.isDual A'.markedChoice
    obtain ⟨p,w,hp⟩ := h.2.2.1
    obtain ⟨p',w',hp'⟩ := h'.2.2.1
    obtain ⟨ℓ,hℓ⟩ := exists_latticeEquiv_of_conj P.mark Q.mark h.1 h'.1 p p' w w' hp hp' x hx
    obtain ⟨e,he⟩ := exists_iso_of_cocharacterEquiv (A := A.Mark) (C := A'.Mark)
      (split A) (split A') ℓ
    refine ⟨e, fun z => ?_⟩
    rw [← hℓ z]
    have H : dualPullback A.markedChoice A'.markedChoice e.hom z =
        z.comp ℓ.toAddMonoidHom.toMultiplicative := by
      refine MonoidHom.ext fun v => ?_
      exact congrArg (fun y => z (ofAdd y)) (he v.toAdd)
    rw [H]

/-- Conjugating the two dual groups carries their markings after left
multiplication by an element of the target dual group. -/
theorem adjust (x : ComplexGL B.n) (hx : ∀ g, g ∈ U.dual ↔ x * g * x⁻¹ ∈ V.dual) :
    ∃ y ∈ V.dual, ∃ e, P.Aligns Q e (y * x) := by
  obtain ⟨hf, hn⟩ := (split A).free_finite_cocharacterLattice
  obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
  have hS : IsMaximalMatrixTorus V.dual (conjEmbed x P.mark).range :=
    isMaximalMatrixTorus_of_centralizer
      (isMatrixTorus_range (Module.finBasis ℤ (cocharacterLattice A.Mark)) _ _ w
        (conjEmbed_diag x P.mark p w hp)) (conjEmbed_centralizer x P.mark hx P.cent)
  have he : (⟨B.n, Q.target.extension, Q.target.connected⟩ :
      MatrixLGroup Gal(AlgebraicClosure F/F)).dual = V.dual := Q.target.dual_eq
  have ha : StandardModel.Algebraic V.dual := by rw [← he]; exact Q.target.model.algebraic
  have hc : IsConnected (V.dual : Set (ComplexGL B.n)) := by rw [← he]; exact Q.target.connected
  obtain ⟨y,hy,hyS⟩ := matrixMaximalTorusConjugacy V.dual ha hc _ _ hS Q.maximal
  refine ⟨y,hy,(P.aligns_iff_range Q _).mpr fun g => ?_⟩
  rw [show y * x * g * (y * x)⁻¹ = y * (x * g * x⁻¹) * y⁻¹ by group, ← hyS]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,conjEmbed_apply _ _ _⟩
  · rintro ⟨z,hz⟩
    rw [conjEmbed_apply] at hz
    exact ⟨z, mul_left_cancel (mul_right_cancel hz)⟩

theorem cartan : P.Cartan where
  adjust x hx := by
    obtain ⟨y,hy,e,he⟩ := P.adjust P x (Subgroup.mem_normalizer_iff.mp hx)
    exact ⟨y, hy, Subgroup.mem_normalizer_iff.mpr ((P.aligns_iff_range P _).mp ⟨e,he⟩)⟩
  centralizer x hx hc := by
    have he : (⟨B.n, P.target.extension, P.target.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual = U.dual := P.target.dual_eq
    rw [← he] at hx ⊢
    obtain ⟨p,w,hp⟩ := (P.target.model.isDual A.markedChoice).2.2.1
    have hd : ∀ s ∈ P.mark.range, ∃ d : Fin B.n → ℂ, (p * s * p⁻¹).val = Matrix.diagonal d := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_,hp z⟩
    have h := P.target.model.isDual A.markedChoice
    obtain ⟨t,ht,heq⟩ := Langlands.Group.matrixTorusFixingInner B.n
      (⟨B.n, P.target.extension, P.target.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual P.mark.range
      (Endoscopy.Data.isPolynomiallyDefined_dual
        (L := ⟨B.n, P.target.extension, P.target.connected⟩) P.target.model.algebraic)
      P.target.connected P.target.model.reductive h.2.1
      (MatrixClosure.isConnected_of_isMatrixTorus P.maximal.1) ⟨p,hd⟩ h.2.2.2.1 x
      (fun g => (Subgroup.mem_normalizer_iff.mp hx g).symm)
      (fun s hs => (Subgroup.mem_centralizer_iff.mp hc s hs).symm)
    exact ⟨t, h.2.1 ht, heq⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
