import Langlands.Stabilization.TwistedElliptic.MarkedOrbits
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof

/-! # Galois invariance and ellipticity of the transferred marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
open FixedTate (at_comp at_base split conjugate conjugate_at action_comp)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {T S : EndoscopicTorus L} {A : EllipticEndoscopy L}
  {U : CommGroupScheme (Spec (CommRingCat.of F))} {i : U.toGrp ⟶ A.M.group}

def delta (T S : EndoscopicTorus L) (w : T.Target ≃* S.Target) (σ : Gal F) : MulAut S.Target :=
  (S.gal σ)⁻¹ |>.trans w.symm |>.trans (T.gal σ) |>.trans w

omit [NumberField F] in
theorem delta_apply (w : T.Target ≃* S.Target) (σ : Gal F) (x : T.Target) :
    delta T S w σ (σ • w x) = w (σ • x) := by
  change w (σ • w.symm (σ⁻¹ • σ • w x)) = _
  rw [inv_smul_smul, MulEquiv.symm_apply_apply]

variable {w : T.Target ≃* A.I.T.Target} {f : T.coinv.toGrp ≅ U.toGrp} {y : Geom A.M.group}

theorem delta_weyl (hy : ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹)
    (σ : Gal F) : delta T A.I.T w σ ∈ A.I.Weyl := by
  apply ((A.I.T.comparison A.orbits A.I.κ).2.2 A.H _).mpr
  refine ⟨y⁻¹ * (σ • y), ?_⟩
  intro b
  obtain ⟨a,rfl⟩ := MulAction.surjective σ b
  obtain ⟨x,rfl⟩ := w.surjective a
  change _ * A.M.incl _ * _ = A.M.incl (delta T A.I.T w σ (σ • w x))
  have he := onPoints_smul (f.hom ≫ i) σ x
  rw [hy, hy, smul_mul', smul_mul', smul_inv', ← A.M.incl_smul] at he
  rw [delta_apply, mul_inv_rev, inv_inv]
  calc
    _ = y⁻¹ * ((σ • y) * A.M.incl (σ • w x) * (σ • y)⁻¹) * y := by group
    _ = _ := by rw [← he]; group

omit [NumberField F] in
theorem push_action (σ : Gal F) (ν : X T.Usc) :
    latticeAction T.coinv σ (push T ν) = push T (latticeAction T.Usc σ ν) := by
  rw [push_apply, push_apply, ← Category.assoc, ← Category.assoc, latticeAction_comp,
    latticeAction_comp, latticeAction_comp, Category.assoc, Category.assoc]

variable {J : PreIndex L}

theorem invariant (B : Frame T J.T) (v : T.Target ≃* J.T.Target)
    (hv : ∀ x, atGeom (CommGroupScheme.groupHom B.e.hom) x = v x)
    (hr : Reduced (J.T.endoPairs J.κ)) (hd : ∀ σ, delta T J.T v σ ∈ J.Weyl)
    (σ : Gal F) (ν : X T.Usc) :
    J.κ.val (ofAdd (B.move (latticeAction T.Usc σ ν))) = J.κ.val (ofAdd (B.move ν)) := by
  obtain ⟨e,he,hpres,_⟩ := weyl_le_stabilizer hr (hd σ)
  have hf : conjugate σ B.e.hom ≫ e.hom = B.e.hom := by
    apply WeylPoints.hom_ext_atGeom T.isSplitTorus_coinv J.T.isSplitTorus_coinv
    intro x
    obtain ⟨x,rfl⟩ := MulAction.surjective σ x
    rw [at_comp, conjugate_at, he, hv, hv, delta_apply]
  obtain ⟨z,hz,hκ⟩ := hpres (latticeAction J.T.Usc σ (B.move ν))
  have h : z = B.move (latticeAction T.Usc σ ν) := by
    apply push_injective J.T
    rw [hz, ← push_action, B.move_push, action_comp, push_action, Category.assoc, hf, B.move_push]
  rw [← h,hκ]
  exact J.κ.property σ _

theorem dual (B : Frame T J.T) (v : T.Target ≃* J.T.Target)
    (hv : ∀ x, atGeom (CommGroupScheme.groupHom B.e.hom) x = v x)
    (hr : Reduced (J.T.endoPairs J.κ)) (hd : ∀ σ, delta T J.T v σ ∈ J.Weyl) :
    ∃ κ : T.DualPoint, ∀ ν, κ.val (ofAdd ν) = J.κ.val (ofAdd (B.move ν)) := by
  refine ⟨⟨J.κ.val.comp B.linear.toLinearMap.toAddMonoidHom.toMultiplicative, ?_⟩, fun _ => rfl⟩
  exact invariant B v hv hr hd

theorem fixed_zero {V : CommGroupScheme (Spec (CommRingCat.of F))}
    (ht : IsTorus V.toGrp) (ha : IsAnisotropic V.toGrp) (z : X V)
    (hz : ∀ σ : Gal F, latticeAction V σ z = z) : z = 0 := by
  have : IsAffine V.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ ht
  have : IsAffineHom V.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨ν,hν⟩ := (galoisInvariantLattices F (AlgebraicClosure F) V).2.surjective ⟨z,hz⟩
  have hν' : cocharacterLattice.baseChange (toAlgebraicClosure F) V ν = z := congrArg Subtype.val hν
  have h := FixedTate.vanish_projection ht ha (𝟙 V.toGrp) ν
  rw [← hν']
  rw [geomTorusMap_id, Category.comp_id] at h
  exact h

theorem central_equivariant (hi : A.EllipticTorus i)
    (hy : ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹)
    (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.coinv.toGrp) (σ : Gal F)
    (t : Geom (Gm (Spec (CommRingCat.of F))).toGrp) :
    w (onPoints c (σ • t)) = σ • w (onPoints c t) := by
  have he (x : Geom (Gm (Spec (CommRingCat.of F))).toGrp) :
      onPoints (c ≫ f.hom ≫ i) x = A.M.incl (w (onPoints c x)) := by
    have hcenter : IsCentralPoint (onPoints (c ≫ f.hom ≫ i) x) := by
      rw [← Category.assoc]; exact hi.2 (c ≫ f.hom) x
    calc
      _ = y⁻¹ * onPoints (c ≫ f.hom ≫ i) x * y := by
        rw [(commute_of_mem_center hcenter y⁻¹).eq.symm, inv_mul_cancel_right]
      _ = _ := by rw [StableIndexCount.onPoints_comp, hy]; group
  apply A.M.incl_injective
  rw [A.M.incl_smul, ← he, ← he, onPoints_smul]

theorem elliptic (B : Frame T A.I.T)
    (hw : ∀ x, atGeom (CommGroupScheme.groupHom B.e.hom) x = w x)
    (hi : A.EllipticTorus i)
    (hy : ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹) : T.Elliptic := by
  apply isAnisotropic_of_cocharacter_eq_zero
  intro ν
  let D := toAlgebraicClosure F
  let M := Gm (Spec (CommRingCat.of F))
  let z : X T.Usc := cocharacterLattice.baseChange D T.Usc ν
  let c := CommGroupScheme.groupHom ν ≫ T.j ≫ T.R.r ≫ T.norm
  let u := geomTorusMap c ≫ B.e.hom
  have eq : push A.I.T (B.move z) = cocharacterLattice.baseChange D M (𝟙 M) ≫ u := by
    rw [B.move_push, push_apply]
    unfold u c
    rw [geomTorusMap_comp, geomTorusMap_comp, geomTorusMap_comp]
    change (((Gm.commBaseChangeIso D).inv ≫ (CommGroupScheme.baseChange D).map ν) ≫ _ ≫ _ ≫ _) ≫ _ =
      ((Gm.commBaseChangeIso D).inv ≫ (CommGroupScheme.baseChange D).map (𝟙 M)) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    simp only [Category.assoc]
    rfl
  have h : B.move z = 0 := by
    apply fixed_zero A.I.T.torusUsc A.D.elliptic
    intro σ
    have hu : conjugate σ u = u := by
      apply WeylPoints.hom_ext_atGeom (split (show IsTorus M.toGrp from ?_)) A.I.T.isSplitTorus_coinv
      · intro a
        obtain ⟨x,rfl⟩ := MulAction.surjective σ a
        rw [conjugate_at]
        unfold u
        rw [at_comp, at_comp, at_base, at_base, hw, hw, central_equivariant hi hy]
      · exact isSplitTorus_gm.isTorus
    apply push_injective A.I.T
    rw [← push_action, eq, action_comp, hu]
    exact congrArg (fun v => v ≫ u)
      (cocharacterLattice.galoisRepresentation_baseChange F (AlgebraicClosure F) M σ (𝟙 M))
  apply cocharacterLattice.algebraBaseChange_injective F (AlgebraicClosure F) T.Usc
  rw [map_zero]
  apply B.linear.injective
  exact h.trans (LinearEquiv.map_zero B.linear).symm

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
