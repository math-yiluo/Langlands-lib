import Langlands.Stabilization.TwistedElliptic.CorrectionClasses
import Langlands.Stabilization.TwistedElliptic.GeometricAdelicEvaluation
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Local constancy of conjugation on geometric torus morphisms -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.GeometricEvaluation

open GroupScheme TorusResolution

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F]

/-- A geometric homomorphism intertwines Galois actions after conjugation. -/
theorem atGeom_conjugate {G H : GroupScheme (Spec (CommRingCat.of F))} (σ : Gal F)
    (f : overClosure G ⟶ overClosure H) (x : Geom G) :
    atGeom (conjugate σ f) (σ • x) = σ • atGeom f x := by
  simpa only [eval_atGeom] using eval_conjugate_geom σ f x

/-- The conjugate is constant on each left coset `σU` of the fixing
subgroup of a finite field of definition. -/
theorem lc_conjugate [NumberField F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (ht : IsTorus T.toGrp) (hu : IsTorus U.toGrp) (f : overClosure T.toGrp ⟶ overClosure U.toGrp) :
    IsLocallyConstant (fun σ : Gal F => conjugate σ f) := by
  have := ht.quasiCompact
  have := ht.quasiSeparated
  have := hu.smooth
  let D := Descent.FiniteStage.homModel F (AlgebraicClosure F) f
  have := D.fieldOfDefinition.2
  apply InnerFormCochain.isLocallyConstant_of_fixing _ D.fieldOfDefinition.1
  intro σ τ hτ
  have he : conjugate τ f = f := (descentConjugate_eq_iff _ _ _ f).mpr
    (LatticeGaloisContinuity.descent_comm_of_model D.fieldOfDefinition D.hom f D.recovery τ
      ((D.fieldOfDefinition.1.mem_fixingSubgroup_iff τ).mp hτ))
  apply hom_ext_geom_torus ht hu
  intro x
  obtain ⟨y, rfl⟩ := MulAction.surjective (σ * τ) x
  change atGeom (conjugate (σ * τ) f) ((σ * τ) • y) =
    atGeom (conjugate σ f) ((σ * τ) • y)
  rw [atGeom_conjugate, mul_smul, mul_smul, atGeom_conjugate, ← atGeom_conjugate τ, he]

end Langlands.Stabilization.TwistedElliptic.GeometricEvaluation
