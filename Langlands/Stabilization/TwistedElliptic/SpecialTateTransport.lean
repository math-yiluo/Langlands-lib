import Langlands.Stabilization.TwistedElliptic.SpecialTateLattice
import Langlands.Stabilization.TwistedElliptic.CorrectionPoints
import Langlands.Stabilization.TwistedElliptic.FixedTateTransportProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Comparing the fixed Tate classes in special-point resolutions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialTate

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution
open Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy
open FixedTate (at_comp at_base at_add conjugate conjugate_at onClasses onClasses_comp
  onClasses_base onClasses_add onClasses_action)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  (U V : AdmissibleTriple D) {e : Geom L.group → Geom L.group}
  (b : U.pair.base.R.Alignment V.pair.base.R e) (B : b.Correction)

/-- The fixed covering torus in the middle term of the chosen special resolution. -/
abbrev arrow : U.A.I.T.Usc.toGrp ⟶ U.pair.base.R.Tsc.toGrp :=
  U.A.I.T.j ≫ U.alignment.sc.hom

theorem fixed (x : Geom U.A.I.T.Usc.toGrp) :
    onPoints U.pair.base.R.v (onPoints U.pair.base.R.r (onPoints (arrow U) x)) = 1 := by
  have h := congrArg (fun f => onPoints f (onPoints U.A.E.torus.j x)) U.alignment.commutes
  simp only [StableIndexCount.onPoints_comp, FixedTate.fixed_point, map_one] at h
  unfold arrow
  rw [StableIndexCount.onPoints_comp]
  exact h.symm

/-- Transport the fixed covering torus by the middle map of the alignment. -/
abbrev moved : geometric U.A.I.T.Usc ⟶ geometric V.pair.base.R.Tsc :=
  geomTorusMap (arrow U) ≫ Additive.ofMul b.b.hom

/-- Restrict the first correction to the fixed covering torus. -/
abbrev errorMap (σ : Gal F) : geometric U.A.I.T.Usc ⟶ geometric V.pair.base.R.Ssc :=
  geomTorusMap (arrow U) ≫ geomTorusMap U.pair.base.R.r ≫ Additive.ofMul (B.Z σ)

theorem moved_at (x : Geom U.A.I.T.Usc.toGrp) :
    atGeom (CommGroupScheme.groupHom (moved U V b)) x = geomIso b.b (onPoints (arrow U) x) := by
  unfold moved
  rw [at_comp, at_base]
  rfl

/-- Only the correction through the stable covering torus survives on the fixed torus. -/
theorem conjugate_moved (σ : Gal F) :
    conjugate σ (moved U V b) = moved U V b + errorMap U V b B σ ≫ geomTorusMap V.pair.base.R.f := by
  apply WeylPoints.hom_ext_atGeom (FixedTate.split U.A.I.T.torusUsc)
    (FixedTate.split V.pair.base.R.maxTsc.1)
  intro z
  obtain ⟨x,rfl⟩ := MulAction.surjective σ z
  rw [conjugate_at, moved_at, at_add, moved_at, at_comp, at_base]
  unfold errorMap
  rw [at_comp, at_base, at_comp, at_base, onPoints_smul]
  have h := B.actB σ (onPoints (arrow U) x)
  rw [fixed, smul_one, show atGeom (B.V σ) 1 = 1 by simp [atGeom], mul_one] at h
  exact h

private theorem middle_class (p : S.toGrp ⟶ U.A.I.T.Usc.toGrp)
    (z : Cocycle (Gal F) (Classes S)) (hz : IsLocallyConstant z.val) :
    ∃ x : U.pair.base.R.tori.classes.cycles,
      x.val = (1,fun σ => classMap (arrow U) (classMap p (z.val σ)),1) ∧
      U.alignment.toSpecial (U.A.I.T.fromFixed
        (mapContinuousH1Hom (classMap p) (classMap_action p) (lcClass z hz))) =
        U.pair.base.R.tori.classes.classOf x := by
  let T := U.A.I.T
  change ∃ x : U.pair.base.R.tori.classes.cycles, _ ∧
    U.alignment.toSpecial (T.R.tori.classes.fromH1 (classMap T.j) (classMap_action T.j) T.classMap_zero
      (lcClass (mapCocycle (classMap p) (classMap_action p) z) (hz.comp _))) = _
  rw [CoeffComplex.fromH1_lcClass]
  let v := T.R.tori.classes.middleCycle (classMap T.j) (classMap_action T.j)
    T.classMap_zero (mapCocycle (classMap p) (classMap_action p) z) (hz.comp _)
  refine ⟨U.alignment.inclusion.cycles v,?_,rfl⟩
  refine Prod.ext rfl (Prod.ext (funext fun σ => ?_) (map_one (classMap U.alignment.quotient.hom)))
  exact classMap_comp T.j U.alignment.sc.hom (classMap p (z.val σ))

variable (φ : U.pair.base.R.tori.classes.Transport V.pair.base.R.tori.classes) (hφ : b.Induces B φ)
  (p : S.toGrp ⟶ U.A.I.T.Usc.toGrp) (q : S.toGrp ⟶ V.A.I.T.Usc.toGrp)
  (k : geometric S ⟶ geometric V.pair.base.R.Ssc)

include hφ in
private theorem first_identity
    (hk : geomTorusMap p ≫ moved U V b =
      geomTorusMap q ≫ geomTorusMap (arrow V) + k ≫ geomTorusMap V.pair.base.R.f)
    (x : Classes S) :
    φ.b (classMap (arrow U) (classMap p x)) = classMap (arrow V) (classMap q x) *
      classMap V.pair.base.R.f (onClasses k x) := by
  have he := congrArg (fun a => onClasses a x) hk
  dsimp only [moved] at he
  rw [onClasses_comp, onClasses_base, onClasses_comp, onClasses_base,
    onClasses_add, onClasses_comp, onClasses_comp, onClasses_base,
    onClasses_base, onClasses_base] at he
  refine Eq.trans ?_ he
  generalize classMap (arrow U) (classMap p x) = z
  induction z using QuotientGroup.induction_on with
  | _ z => exact hφ.2.1 z

include hφ in
private theorem second_identity
    (hk : ∀ σ, conjugate σ k = k + geomTorusMap p ≫ errorMap U V b B σ)
    (σ : Gal F) (x : Classes S) :
    classAction V.pair.base.R.Ssc σ (onClasses k x) = Mul.mul (α := Classes V.pair.base.R.Ssc)
      (onClasses k (classAction S σ x)) (φ.U σ (classMap (arrow U) (classMap p x))) := by
  rw [onClasses_action, hk, onClasses_add]
  apply congrArg (Mul.mul (α := Classes V.pair.base.R.Ssc) (onClasses k (classAction S σ x)))
  unfold errorMap
  rw [onClasses_comp, onClasses_base, onClasses_comp, onClasses_base, onClasses_comp,
    onClasses_base, classMap_action, classMap_action]
  generalize classMap (arrow U) (classMap p x) = z
  induction z using QuotientGroup.induction_on with
  | _ z => exact (hφ.2.2.2.1 σ z).symm

include hφ in
private theorem compare_from_common
    (hk : geomTorusMap p ≫ moved U V b =
      geomTorusMap q ≫ geomTorusMap (arrow V) + k ≫ geomTorusMap V.pair.base.R.f)
    (hk' : ∀ σ, conjugate σ k = k + geomTorusMap p ≫ errorMap U V b B σ)
    (t : First S) :
    φ.onH0 (U.alignment.toSpecial (U.A.I.T.fromFixed
      (mapContinuousH1Hom (classMap p) (classMap_action p) t))) =
      V.alignment.toSpecial (V.A.I.T.fromFixed
        (mapContinuousH1Hom (classMap q) (classMap_action q) t)) := by
  obtain ⟨z,hz,h⟩ := t.property
  rw [← (Subtype.ext h : lcClass z hz = t)]
  obtain ⟨x,hx,hx'⟩ := middle_class U p z hz
  obtain ⟨y,hy,hy'⟩ := middle_class V q z hz
  rw [hx',hy']
  exact FixedTate.compare_middle (M := Classes S) φ (fun m => classMap (arrow U) (classMap p m))
    (fun m => classMap (arrow V) (classMap q m)) (onClasses k)
    (first_identity U V b B φ hφ p q k hk) (second_identity U V b B φ hφ p k hk') z hz x y hx hy

set_option maxHeartbeats 4000000 in
/-- A canonical comparison preserving the special characters preserves the geometric
characters on any two cocharacters matched by the lift of the alignment. -/
theorem character_eq (C : U.pair.base.R.ClassH0 ≃ₜ* V.pair.base.R.ClassH0)
    (hC : U.pair.base.R.Canonical V.pair.base.R e C)
    (hev : ∀ z, V.pair.eval (C z) = U.pair.eval z)
    (ν : X U.A.I.T.Usc) (ν' : X V.A.I.T.Usc)
    (hν : ν ≫ moved U V b = ν' ≫ geomTorusMap (arrow V)) :
    U.A.I.κ.val (ofAdd ν) = V.A.I.κ.val (ofAdd ν') := by
  obtain ⟨B⟩ := (hC.2 b).1
  obtain ⟨φ,hφ⟩ := ((hC.2 b).2 B).1
  obtain ⟨S,p,q,x,k,hS,ha,hx,hx',hk,hk'⟩ := common (moved U V b) (arrow V) V.pair.base.R.f
    (errorMap U V b B) (conjugate_moved U V b B) (stable_injective V.pair.base.R)
    U.A.I.T.torusUsc V.A.I.T.torusUsc U.A.good.1 V.A.good.1 ν ν' hν
  obtain ⟨d,hd,-⟩ := (geometricCharacter S hS ha).2
  let t := d (coinvariant S (ofAdd x))
  have ht : TateImage S x t := (hd x t).mp rfl
  have hu := (preCharacter S hS ha).2 U.A.I.T.Usc p U.A.I.T.torusUsc U.A.good.1 x t ht
  have hv := (preCharacter S hS ha).2 V.A.I.T.Usc q V.A.I.T.torusUsc V.A.good.1 x t ht
  rw [hx] at hu
  rw [hx'] at hv
  have h := compare_from_common U V b B φ hφ p q k hk hk' t
  rw [((hC.2 b).2 B).2 φ hφ] at h
  change U.A.D.κ.val (ofAdd ν) = V.A.D.κ.val (ofAdd ν')
  rw [U.A.D.induces _ _ hu, V.A.D.induces _ _ hv, ← U.restricts, ← V.restricts]
  exact congrArg Circle.toUnits ((hev _).symm.trans (congrArg V.pair.eval h))

end Langlands.Stabilization.TwistedElliptic.SpecialTate
