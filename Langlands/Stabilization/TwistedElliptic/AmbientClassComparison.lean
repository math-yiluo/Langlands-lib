import Langlands.Stabilization.TwistedElliptic.AmbientTorusComparison
import Langlands.Stabilization.TwistedElliptic.FixedTateClasses
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # Independence of the ambient adelic class group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable {F : Type u} [Field F] [NumberField F]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {I G J H : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}

namespace AmbientComparison

open FixedTate (onClasses onClasses_comp onClasses_base onClasses_add)

private theorem classes_twist (hT : IsTorus T.toGrp) (σ : Gal F)
    (f : geometric T ⟶ geometric U) (x : Classes T) :
    onClasses (twist σ f) (classAction T σ x) = classAction U σ (onClasses f x) := by
  rw [twist_eq_conjugate hT, FixedTate.onClasses_action]

private theorem classes_iso (e : geometric T ≅ geometric U) :
    Function.Bijective (onClasses e.hom) :=
  classes_bijective (CommGroupScheme.groupIso e) _ (fun _ => rfl)

variable (C : Comparison R S)

private theorem classes_square (x : Classes R.Tsc) :
    onClasses C.b.hom (classMap R.r x) = classMap S.r (onClasses C.a.hom x) := by
  have h := congrArg (fun f => onClasses f x) C.square
  simpa only [onClasses_comp, onClasses_base] using h.symm

private theorem classes_actA (σ : Gal F) (x : Classes R.Tsc) :
    classAction S.Tsc σ (onClasses C.a.hom x) = onClasses C.a.hom (classAction R.Tsc σ x) *
      onClasses (C.d σ) (classAction R.T σ (classMap R.r x)) := by
  have h := congrArg (fun f => onClasses f (classAction R.Tsc σ x)) (sub_eq_iff_eq_add'.mp (C.actA σ))
  simpa only [classes_twist R.maxTsc.1, onClasses_add, onClasses_comp, onClasses_base,
    classMap_action] using h

private theorem classes_actB (σ : Gal F) (x : Classes R.T) :
    classAction S.T σ (onClasses C.b.hom x) = onClasses C.b.hom (classAction R.T σ x) *
      classMap S.r (onClasses (C.d σ) (classAction R.T σ x)) := by
  have h := congrArg (fun f => onClasses f (classAction R.T σ x)) (sub_eq_iff_eq_add'.mp (C.actB σ))
  simpa only [classes_twist R.maxT.1, onClasses_add, onClasses_comp, onClasses_base] using h

private theorem classes_actU (σ τ : Gal F) (x : Classes R.T) :
    classAction S.Tsc σ (onClasses (C.d τ) (classAction R.T τ x)) =
      onClasses (C.d (σ * τ)) (classAction R.T (σ * τ) x) /
        onClasses (C.d σ) (classAction R.T σ (classAction R.T τ x)) := by
  have h := congrArg (fun f => onClasses f (classAction R.T (σ * τ) x))
    (sub_eq_iff_eq_add.mp (C.actD σ τ).symm)
  have hστ : classAction R.T (σ * τ) x = classAction R.T σ (classAction R.T τ x) := by
    rw [map_mul]
    rfl
  rw [eq_div_iff_mul_eq']
  simpa only [onClasses_add, hστ, classes_twist R.maxT.1] using h.symm

/-- Evaluation on classes uses the correction at the translated argument. -/
def Comparison.transport : R.shiftedAmbient.Transport S.shiftedAmbient where
  a := onClasses C.a.hom
  b := onClasses C.b.hom
  c := MonoidHom.id _
  squareF := classes_square C
  squareG _ := Subsingleton.elim (α := PUnit.{u+1}) _ _
  U σ := (onClasses (C.d σ)).comp (classAction R.T σ)
  V _ := 1
  W _ _ := 1
  lcU y := (C.lc.prodMk (AdelicCoefficient.isLocallyConstant_classes R.T R.maxT.1 y)).comp
    fun p => onClasses p.1 p.2
  lcV _ := IsLocallyConstant.one
  lcW _ := IsLocallyConstant.one
  actA := classes_actA C
  actB σ y := by rw [MonoidHom.one_apply, mul_one]; exact classes_actB C σ y
  actC _ _ := Subsingleton.elim (α := PUnit.{u+1}) _ _
  actU σ τ y := by rw [MonoidHom.one_apply, one_mul]; exact classes_actU C σ τ y
  actV _ _ _ := by simp
  actW _ _ _ _ := by simp

/-- The comparison induces an isomorphism on the cohomology of the shifted rows. -/
def Comparison.equiv : R.AmbientClassH1 ≃* S.AmbientClassH1 :=
  MulEquiv.ofBijective C.transport.onH0 (C.transport.onH0_bijective
    (classes_iso C.a) (classes_iso C.b) Function.bijective_id)

end AmbientComparison

namespace TorusResolution

variable (R S)

/-- Invariance of the ambient group under an inner identification, independently
of the source group of either resolution. -/
theorem ambientClass_equiv_of_inner (φ : overClosure G ≅ overClosure H)
    (hφ : Singular.IsInnerGeometric (AlgebraicClosure F) φ) :
    Nonempty (R.AmbientClassH1 ≃* S.AmbientClassH1) := by
  obtain ⟨C⟩ := AmbientComparison.exists_comparison R S φ hφ
  exact ⟨C.equiv⟩

/-- Ambient class orders agree for isomorphic ambient groups. -/
theorem ambientClass_card_of_iso (e : G ≅ H) :
    Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1 := by
  let φ := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e
  have hφ : Singular.IsInnerGeometric (AlgebraicClosure F) φ := by
    intro σ
    refine ⟨1, ?_⟩
    rw [innerIso_one_hom, Category.comp_id]
    exact (descentConjugate_baseChange (algebraBaseMap F (AlgebraicClosure F))
      (galoisBaseMap F (AlgebraicClosure F) σ) (galoisBaseMap_over F (AlgebraicClosure F) σ) e.hom).symm
  obtain ⟨E⟩ := ambientClass_equiv_of_inner R S φ hφ
  exact Nat.card_congr E.toEquiv

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
