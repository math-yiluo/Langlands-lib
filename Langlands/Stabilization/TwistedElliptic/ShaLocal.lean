import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisProof
import Langlands.Global.AdelicGroupLocalPoints

/-! # From a geometric adelic coboundary to the Hasse kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Galois Endoscopy Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace ShaOne

section Evaluation

variable {L : Type} [Field L] [Algebra F L]
  (π : 𝔸[F] →ₐ[F] L) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- Specialization at a place with a chosen geometric embedding. -/
def evaluation : GeomAdeles F →ₐ[F] AlgebraicClosure L :=
  Algebra.TensorProduct.lift j ((IsScalarTower.toAlgHom F L (AlgebraicClosure L)).comp π)
    (fun _ _ => Commute.all _ _)

theorem evaluation_diagonal (x : Geom G) :
    Lie.affineMap G (evaluation π j) (diagonal G x) = Lie.affineMap G j x := by
  rw [Adelic.diagonal, ← Lie.affineMap_comp, evaluation, Algebra.TensorProduct.lift_comp_includeLeft]

theorem evaluation_sigma (σ : Gal L) :
    (evaluation π j).comp (sigma (decompositionMonoidHom L j σ)) =
      (σ.restrictScalars F).toAlgHom.comp (evaluation π j) := by
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc, sigma, Algebra.TensorProduct.map_comp_includeLeft,
      ← AlgHom.comp_assoc, AlgHom.comp_assoc (σ.restrictScalars F).toAlgHom,
      evaluation, Algebra.TensorProduct.lift_comp_includeLeft]
    exact AlgHom.ext (decompositionMonoidHom_apply j σ)
  · change ((evaluation π j).comp (sigma _)).comp Algebra.TensorProduct.includeRight =
      ((σ.restrictScalars F).toAlgHom.comp (evaluation π j)).comp Algebra.TensorProduct.includeRight
    rw [AlgHom.comp_assoc, sigma, Algebra.TensorProduct.map_comp_includeRight,
      ← AlgHom.comp_assoc, AlgHom.comp_assoc (σ.restrictScalars F).toAlgHom,
      evaluation, Algebra.TensorProduct.lift_comp_includeRight']
    exact AlgHom.ext fun y => (σ.commutes (π y)).symm

theorem evaluation_action (σ : Gal L) (x : Lie.AffinePoints G (GeomAdeles F)) :
    Lie.affineMap G (evaluation π j) (action G (decompositionMonoidHom L j σ) x) =
      σ • (Lie.affineMap G (evaluation π j) x : NumberFieldHasseKernel.ClosurePoints G L) := by
  change Lie.affineMap G (evaluation π j) (Lie.affineMap G (sigma _) x) =
    Lie.affineMap G (σ.restrictScalars F).toAlgHom (Lie.affineMap G (evaluation π j) x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, evaluation_sigma]

include π in
theorem trivialAt (z : GaloisZ1 G) (x : Lie.AffinePoints G (GeomAdeles F))
    (hx : ∀ σ : Gal F, diagonal G (z.val.val σ) = x * (action G σ x)⁻¹) :
    NumberFieldHasseKernel.IsLocallyTrivialAt G L j z.val := by
  refine ⟨Lie.affineMap G (evaluation π j) x, fun σ => ?_⟩
  rw [← evaluation_diagonal π, hx, map_mul, map_inv, evaluation_action]

end Evaluation

end ShaOne

/-- Forget local constancy of a nonabelian class. -/
def GaloisH1.forget : GaloisH1 G ↪ TwistedConjugacy.H1 (Gal F) (Geom G) where
  toFun := Quotient.map (fun z : GaloisZ1 G => z.val) (fun _ _ h => h)
  inj' := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ z =>
      induction y using Quotient.inductionOn with
      | _ t =>
        change Quotient.mk (TwistedConjugacy.cohomologySetoid (Gal F) (Geom G)) z.val =
          Quotient.mk _ t.val → _
        intro h
        have h' := Quotient.exact h
        exact Quotient.sound h'

namespace ShaOne

theorem mem_galoisKernel (c : ShaOne G) :
    GaloisH1.forget c.val ∈ NumberFieldHasseKernel.GaloisKernel G := by
  obtain ⟨z,x,hz,hx⟩ := c.property
  refine ⟨z.val,z.property, congrArg GaloisH1.forget hz, ?_, ?_⟩
  · intro v
    exact trivialAt (L := v.adicCompletion F) (adeleProjection F (.inr v))
      ((PlaceEmbeddings.standard F).finite v) z x hx
  · intro w _
    exact trivialAt (L := w.Completion) (adeleProjection F (.inl w))
      ((PlaceEmbeddings.standard F).infinite w) z x hx

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

private def classes : NumberFieldHasseKernel F G ≃ NumberFieldHasseKernel.GaloisKernel G :=
  (Equiv.ofInjective _ (numberFieldHasseKernelGalois F G).1).trans
    (Equiv.subtypeEquivProp (numberFieldHasseKernelGalois F G).2)

/-- Localization of the geometric adelic kernel in the torsor Hasse kernel. -/
def toHasse : ShaOne G ↪ NumberFieldHasseKernel F G :=
  Function.Embedding.trans
    ⟨fun c => ⟨GaloisH1.forget c.val, mem_galoisKernel c⟩,
      fun _ _ h => Subtype.ext (GaloisH1.forget.injective (congrArg Subtype.val h))⟩
    classes.symm.toEmbedding

theorem galoisClass_toHasse (c : ShaOne G) :
    NumberFieldHasseKernel.galoisClass G (toHasse c) = GaloisH1.forget c.val :=
  congrArg Subtype.val (classes.apply_symm_apply ⟨GaloisH1.forget c.val, mem_galoisKernel c⟩)

theorem finite_of_finite_hasse [Finite (NumberFieldHasseKernel F G)] : Finite (ShaOne G) :=
  Finite.of_injective toHasse toHasse.injective

theorem subsingleton_of_subsingleton_hasse [Subsingleton (NumberFieldHasseKernel F G)] :
    Subsingleton (ShaOne G) :=
  ⟨fun _ _ => toHasse.injective (Subsingleton.elim _ _)⟩

end ShaOne

end Langlands.Stabilization.TwistedElliptic
