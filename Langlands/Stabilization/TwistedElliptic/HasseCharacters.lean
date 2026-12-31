import Langlands.Stabilization.Geometric.Descent.ParameterPairing
import Langlands.Stabilization.TwistedElliptic.HasseOrder

/-! # Transporting character pairings on Hasse kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Singular Geometric.Descent.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

/-- A pointed identification of locally trivial classes with characters of
the localization kernel of the dual centre. -/
structure HasseCharacters {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) where
  equiv : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ
  neutral : equiv NumberFieldHasseKernel.trivial = 1

namespace HasseCharacters

/-- Reindex complex characters through an additive equivalence. -/
def precompose {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddChar B ℂ ≃ AddChar A ℂ where
  toFun χ := χ.compAddMonoidHom e.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv χ := DFunLike.ext _ _ fun b => congrArg χ (e.apply_symm_apply b)
  right_inv χ := DFunLike.ext _ _ fun a => congrArg χ (e.symm_apply_apply a)

variable {F : Type} [Field F] [NumberField F] {I G H : GroupScheme (Spec (CommRingCat.of F))}
  {hI : IsConnectedReductive I} {hG : IsConnectedReductive G} {hH : IsConnectedReductive H}
  (P : HasseCharacters hI) (Q : HasseCharacters hG) (R : HasseCharacters hH)

/-- Evaluation commutes with pushforward on the group and pullback on the dual centre. -/
def Adjoint (f : I ⟶ G) : Prop :=
  ∀ a b, Q.equiv (NumberFieldHasseKernel.map f a) b = P.equiv a (dualCentreShaMap hI hG f b)

variable {P Q R} {f : I ⟶ G} {g : G ⟶ H}

theorem Adjoint.comp (hf : P.Adjoint Q f) (hg : Q.Adjoint R g) : P.Adjoint R (f ≫ g) := by
  intro a b
  rw [hasseKernel_map_comp, hg, hf, sha_comp hI hG f hH g]

theorem Adjoint.cancel_left (h : P.Adjoint R (f ≫ g)) (hf : P.Adjoint Q f)
    (hs : Function.Surjective (NumberFieldHasseKernel.map (F := F) f)) : Q.Adjoint R g := by
  intro a b
  obtain ⟨x, rfl⟩ := hs a
  rw [← hasseKernel_map_comp, h, sha_comp hI hG f hH g, hf]

theorem Adjoint.cancel_right (h : P.Adjoint R (f ≫ g)) (hg : Q.Adjoint R g)
    (hs : Function.Surjective (dualCentreShaMap hG hH g)) : P.Adjoint Q f := by
  intro a b
  obtain ⟨x, rfl⟩ := hs b
  rw [← hg, ← hasseKernel_map_comp, h, sha_comp hI hG f hH g]

variable (f) (hf : Function.Bijective (NumberFieldHasseKernel.map (F := F) f))
  (hd : Function.Bijective (dualCentreShaMap hI hG f))

/-- Transport a pairing on the target back to the source. -/
def pull (Q : HasseCharacters hG)
    (hf : Function.Bijective (NumberFieldHasseKernel.map (F := F) f))
    (hd : Function.Bijective (dualCentreShaMap hI hG f)) : HasseCharacters hI where
  equiv := (Equiv.ofBijective _ hf).trans
    (Q.equiv.trans (precompose (AddEquiv.ofBijective _ hd).symm))
  neutral := by
    change precompose _ (Q.equiv (NumberFieldHasseKernel.map f NumberFieldHasseKernel.trivial)) = 1
    rw [NumberFieldHasseKernel.map_trivial, Q.neutral]
    rfl

theorem adjoint_pull (Q : HasseCharacters hG) : (pull f Q hf hd).Adjoint Q f := by
  intro a b
  exact congrArg (Q.equiv (NumberFieldHasseKernel.map f a))
    ((AddEquiv.ofBijective _ hd).symm_apply_apply b).symm

/-- Descend a pairing on the source to the target. -/
def descend (P : HasseCharacters hI)
    (hf : Function.Bijective (NumberFieldHasseKernel.map (F := F) f))
    (hd : Function.Bijective (dualCentreShaMap hI hG f)) : HasseCharacters hG where
  equiv := (Equiv.ofBijective _ hf).symm.trans
    (P.equiv.trans (precompose (AddEquiv.ofBijective _ hd)))
  neutral := by
    have ht : (Equiv.ofBijective _ hf).symm NumberFieldHasseKernel.trivial =
        NumberFieldHasseKernel.trivial :=
      (Equiv.ofBijective _ hf).symm_apply_eq.mpr (NumberFieldHasseKernel.map_trivial f).symm
    change precompose _ (P.equiv ((Equiv.ofBijective _ hf).symm NumberFieldHasseKernel.trivial)) = 1
    rw [ht, P.neutral]
    rfl

theorem adjoint_descend (P : HasseCharacters hI) : P.Adjoint (descend f P hf hd) f := by
  intro a b
  exact congrArg (fun t => P.equiv t (dualCentreShaMap hI hG f b))
    ((Equiv.ofBijective _ hf).symm_apply_apply a)

end HasseCharacters

end Langlands.Stabilization.TwistedElliptic
