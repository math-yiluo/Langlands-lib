import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction

/-! # The homotopy on adelic classes of the common torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.FixedTate

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A geometric homomorphism carries diagonal points to diagonal points. -/
theorem diagonal_transport {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure G ⟶ overClosure H) (x : Geom G) :
    wideTransport f (diagonal G x) = diagonal H (atGeom f x) := by
  obtain ⟨z,rfl⟩ := (geomEquiv G).surjective x
  unfold atGeom
  rw [MulEquiv.symm_apply_apply]
  change wideTransport f (diagonal G (GaloisPointComparison.baseChangeCoeffEquiv F K G z)) =
    diagonal H (GaloisPointComparison.baseChangeCoeffEquiv F K H (rationalPoints.map f z))
  rw [← wideConst_eq_diagonal, ← wideConst_eq_diagonal, wideTransport_apply, wideConst,
    MulEquiv.symm_apply_apply, wideConst, constantPoint_eq_toUnit, constantPoint_eq_toUnit,
    rationalPoints.map_apply, Category.assoc]

/-- Map on adelic classes, with no equivariance assumed. -/
def onClasses (f : geometric S ⟶ geometric U) : Classes S →* Classes U :=
  QuotientGroup.map _ _ (wideTransport (CommGroupScheme.groupHom f)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(diagonal_transport (CommGroupScheme.groupHom f) x).symm⟩)

theorem onClasses_proj (f : geometric S ⟶ geometric U) (x : WidePoints S.toGrp) :
    onClasses f (proj S x) = proj U (wideTransport (CommGroupScheme.groupHom f) x) := rfl

theorem onClasses_base (f : S.toGrp ⟶ U.toGrp) (x : Classes S) :
    onClasses (geomTorusMap f) x = classMap f x := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    change proj U (wideTransport ((GroupScheme.baseChange (algebraBaseMap F K)).map f) z) =
      proj U (z ≫ f.hom.hom)
    rw [wideTransport_apply, affineBaseChangeEquiv_comp_baseChange, MulEquiv.apply_symm_apply]

theorem onClasses_comp (f : geometric S ⟶ geometric U) (g : geometric U ⟶ geometric V)
    (x : Classes S) : onClasses (f ≫ g) x = onClasses g (onClasses f x) := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    change proj V (wideTransport (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g) z) =
      proj V (wideTransport (CommGroupScheme.groupHom g) (wideTransport (CommGroupScheme.groupHom f) z))
    rw [wideTransport_apply, wideTransport_apply, wideTransport_apply, Grp.comp_hom_hom,
      MulEquiv.symm_apply_apply, Category.assoc]

theorem onClasses_add (f g : geometric S ⟶ geometric U) (x : Classes S) :
    onClasses (f + g) x = onClasses f x * onClasses g x := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    change onClasses (f + g) (proj S z) = onClasses f (proj S z) * onClasses g (proj S z)
    rw [onClasses_proj, onClasses_proj, onClasses_proj, wideTransport_apply,
      wideTransport_apply, wideTransport_apply, ← map_mul, ← map_mul]
    exact congrArg (proj U) (congrArg (Lie.affineBaseChangeEquiv F K U.toGrp (GeomAdeles F))
      (comp_groupHom_add _ f g))

theorem onClasses_action (σ : Gal F) (f : geometric S ⟶ geometric U) (x : Classes S) :
    classAction U σ (onClasses f x) = onClasses (conjugate σ f) (classAction S σ x) := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    change proj U (action U.toGrp σ (wideTransport (CommGroupScheme.groupHom f) z)) =
      proj U (wideTransport (CommGroupScheme.groupHom (conjugate σ f)) (action S.toGrp σ z))
    rw [groupHom_conjugate]
    exact congrArg (proj U) (action_wideTransport_of σ _ _
      (conjHom_point σ (CommGroupScheme.groupHom f)) z)

variable {I J : PreIndex L} {w : I.TorusMap J} (b : I.Lift J w) (B : b.Correction)
  (φ : (preClasses I.P).Transport (preClasses J.P)) (hφ : b.Induces B φ)
  (p : S.toGrp ⟶ I.T.Usc.toGrp) (q : S.toGrp ⟶ J.T.Usc.toGrp)
  (k : geometric S ⟶ geometric J.P.A)

include hφ in
theorem first_identity
    (hk : geomTorusMap p ≫ move b = geomTorusMap q ≫ geomTorusMap J.T.j + k ≫ step J)
    (x : Classes S) :
    φ.b (classMap I.T.j (classMap p x)) = classMap J.T.j (classMap q x) *
      classMap (J.P.i ≫ J.T.j) (onClasses k x) := by
  have he := congrArg (fun a => onClasses a x) hk
  dsimp only [move,step] at he
  rw [onClasses_comp, onClasses_base, onClasses_comp, onClasses_base,
    onClasses_add, onClasses_comp, onClasses_comp, onClasses_base,
    onClasses_base, onClasses_base] at he
  refine Eq.trans ?_ he
  generalize classMap I.T.j (classMap p x) = z
  induction z using QuotientGroup.induction_on with
  | _ z => exact hφ.2.1 z

include hφ in
theorem second_identity
    (hk : ∀ σ, conjugate σ k = k + geomTorusMap p ≫ correction b B σ)
    (σ : Gal F) (x : Classes S) :
    classAction J.P.A σ (onClasses k x) = Mul.mul (α := Classes J.P.A) (onClasses k (classAction S σ x))
      (φ.U σ (classMap I.T.j (classMap p x))) := by
  rw [onClasses_action, hk, onClasses_add]
  apply congrArg (Mul.mul (α := Classes J.P.A) (onClasses k (classAction S σ x)))
  unfold correction
  rw [onClasses_comp, onClasses_base, onClasses_comp, onClasses_base, onClasses_comp,
    onClasses_base, classMap_action, classMap_action]
  generalize classMap I.T.j (classMap p x) = z
  induction z using QuotientGroup.induction_on with
  | _ z => exact (hφ.2.2.2.1 σ z).symm

end Langlands.Stabilization.TwistedElliptic.FixedTate
