import Langlands.Stabilization.TwistedElliptic.MarkedRoots
import Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent

/-! # Galois discrepancies under marked matrix equivalence -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup GeometricRoot WeylPoints Elliptic
  Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {W : Type u} [Group W]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

namespace MatrixRealization

variable {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ} {p : W →* Gal(AlgebraicClosure F/F)}
    {R : Subgroup (ComplexGL n × W)} (M : MatrixRealization p G R) (a : Choice F G)

/-- The prescribed Galois action on the marked torus is realized by an
actual lift of `w` in the extension over `W`. -/
def LiftsAction (w : W) (σ : Γ) (g : ComplexGL n) : Prop :=
  (g,w) ∈ R ∧ ∀ z, g * M.model.embed a z * g⁻¹ =
    M.model.embed a (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative)

theorem exists_liftsAction (w : W) (σ : Γ)
    (hw : ∃ g, (g,w) ∈ R) (hσ : torusAction a (p w)⁻¹ = torusAction a σ⁻¹) :
    ∃ g, M.LiftsAction a w σ g := by
  obtain ⟨g, hg⟩ := hw
  obtain ⟨c, hc, hgc⟩ := M.outer (g, w) hg
  obtain ⟨d, hd, hdz⟩ := (M.model.isDual a).2.2.2.2.2 (p w)
  have he : (d * c⁻¹, (1 : Γ)) ∈ M.extension := by
    have h := M.extension.mul_mem hd (M.extension.inv_mem hc)
    change (d * c⁻¹, p w * (p w)⁻¹) ∈ M.extension at h
    rwa [mul_inv_cancel] at h
  have hr : d * c⁻¹ ∈ kernel R := by
    rw [show kernel R = _ from M.dual_eq.symm]
    exact he
  refine ⟨d * c⁻¹ * g, ?_, fun z => ?_⟩
  · have h := R.mul_mem (show (d * c⁻¹, (1 : W)) ∈ R from hr) hg
    change (d * c⁻¹ * g, 1 * w) ∈ R at h
    rwa [one_mul] at h
  · have hz : M.model.embed a z ∈ kernel R := by
      rw [show kernel R = _ from M.dual_eq.symm]
      exact (M.model.isDual a).2.1 ⟨z, rfl⟩
    have h : g * M.model.embed a z * g⁻¹ = c * M.model.embed a z * c⁻¹ := hgc _ hz
    rw [← hσ, ← hdz, show d * c⁻¹ * g * M.model.embed a z * (d * c⁻¹ * g)⁻¹ =
        d * c⁻¹ * (g * M.model.embed a z * g⁻¹) * (d * c⁻¹)⁻¹ by group, h]
    group

end MatrixRealization

namespace MatrixPairing

open Endoscopy.TransferFactor

private theorem geom_descent (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : Γ) (y : rationalPoints (overClosure G)) :
    geomEquiv G (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G y) = σ • geomEquiv G y := by
  have h := basePoints_descentBasePoint G σ y
  rw [basePoints_eq_baseChangeCoeffEquiv', basePoints_eq_baseChangeCoeffEquiv'] at h
  exact h

private def Commutes {S : Scheme} {k : Type} [Field k]
    (b : Spec (CommRingCat.of k) ⟶ S) (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (ha : a ≫ b = b) {T U : CommGroupScheme S}
    (f f' : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    : Prop :=
  ∀ y : rationalPoints ((GroupScheme.baseChange b).obj T.toGrp),
    rationalPoints.map (CommGroupScheme.groupHom f'.hom) (descentBasePoint b a ha T.toGrp y) =
    descentBasePoint b a ha U.toGrp (rationalPoints.map (CommGroupScheme.groupHom f.hom) y)

private theorem descent_map {S : Scheme} {k : Type} [Field k]
    (b : Spec (CommRingCat.of k) ⟶ S) (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (ha : a ≫ b = b) {T U : CommGroupScheme S}
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    : Commutes b a ha f (descentConj b a ha f) := by
  intro y
  rw [groupHom_descentConj_hom]
  exact (descentBasePoint_comp b a ha (H := T.toGrp) (H' := U.toGrp)
    (CommGroupScheme.groupHom f.hom) y).symm

private theorem geom_map (T S : GroupScheme (Spec (CommRingCat.of F)))
    (f g : overClosure T ⟶ overClosure S) (σ : Γ)
    (hf : ∀ y : rationalPoints (overClosure T),
      rationalPoints.map g (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) T y) =
      descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) S (rationalPoints.map f y)) (a : Geom T) :
    TorusResolution.atGeom g (σ • a) = σ • TorusResolution.atGeom f a := by
  have hm := geom_descent T σ ((geomEquiv T).symm a)
  rw [MulEquiv.apply_symm_apply] at hm
  unfold TorusResolution.atGeom
  rw [← hm, MulEquiv.symm_apply_apply, hf, geom_descent]

private theorem markPoints_conj_aux {T S : CommGroupScheme (Spec (CommRingCat.of F))}
    (e f : geometric T ≅ geometric S) (σ : Γ) (a : Geom T.toGrp)
    (hf : Commutes (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) e f) :
    markPoints f (σ • a) = σ • markPoints e a :=
  geom_map T.toGrp S.toGrp (CommGroupScheme.groupHom e.hom)
    (CommGroupScheme.groupHom f.hom) σ hf a

/-- Conjugation of the torus isomorphism evaluated on geometric points. -/
theorem markPoints_conj {T S : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : geometric T ≅ geometric S) (σ : Γ) (a : Geom T.toGrp) :
    markPoints (GaloisConj.iso σ e) (σ • a) = σ • markPoints e a := by
  exact markPoints_conj_aux e (GaloisConj.iso σ e) σ a
    (descent_map (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      (T := T) (U := S) e)

variable [NumberField F] [TopologicalSpace W] {L : QuasiSplitChart F}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  {A A' : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)
  (Q : MatrixPairing A'.E.torus A'.M.group V)

private theorem marked_lift (w : W) (σ : Γ)
    (hσ : torusAction A.markedChoice (P.projection w)⁻¹ = torusAction A.markedChoice σ⁻¹) :
    ∃ g, P.target.LiftsAction A.markedChoice w σ g := by
  obtain ⟨s, _, hs⟩ := U.split
  refine P.target.exists_liftsAction A.markedChoice w σ ⟨(s w).1, ?_⟩ hσ
  rw [show ((s w).1, w) = s w from Prod.ext rfl (hs w).2.symm]
  exact (hs w).1

theorem simultaneous_lifts (hp : P.projection = Q.projection) (σ : Γ) :
    ∃ w g h, P.target.LiftsAction A.markedChoice w σ g ∧
      Q.target.LiftsAction A'.markedChoice w σ h := by
  have ho := ((torusAction_open A.markedChoice).inter (torusAction_open A'.markedChoice)).preimage
    (show Continuous (fun τ : Γ => σ * τ⁻¹) from continuous_const.mul continuous_inv)
  obtain ⟨w, hw⟩ := P.dense.exists_mem_open ho ⟨σ, by
    simp only [Set.mem_preimage, mul_inv_cancel, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨one_mem _, one_mem _⟩⟩
  obtain ⟨g,hg⟩ := P.marked_lift w σ ((MonoidHom.eq_iff _).mpr (by
    rw [inv_inv]
    exact hw.1))
  obtain ⟨h,hh⟩ := Q.marked_lift w σ ((MonoidHom.eq_iff _).mpr (by
    rw [inv_inv, ← hp]
    exact hw.2))
  exact ⟨w,g,h,hg,hh⟩

variable {e : A.Mark ≅ A'.Mark} {x : ComplexGL B.n}

private theorem aligns_conj (ha : P.Aligns Q e x) {w : W} {σ : Γ} {g h : ComplexGL B.n}
    (hg : P.target.LiftsAction A.markedChoice w σ g)
    (hh : Q.target.LiftsAction A'.markedChoice w σ h) :
    P.Aligns Q (GaloisConj.iso σ e) (h * x * g⁻¹) := by
  have hg' : ∀ z, g * P.mark z * g⁻¹ =
      P.mark (z.comp (torusAction A.markedChoice σ⁻¹).toAddMonoidHom.toMultiplicative) := hg.2
  have hh' : ∀ z, h * Q.mark z * h⁻¹ =
      Q.mark (z.comp (torusAction A'.markedChoice σ⁻¹).toAddMonoidHom.toMultiplicative) := hh.2
  intro z
  let t := z.comp (torusAction A'.markedChoice σ).toAddMonoidHom.toMultiplicative
  have ht : t.comp (torusAction A'.markedChoice σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
    apply MonoidHom.ext
    intro v
    change z (Multiplicative.ofAdd (torusAction A'.markedChoice σ
      (torusAction A'.markedChoice σ⁻¹ v.toAdd))) = z v
    rw [torusAction_apply_inv]
    rfl
  rw [dualPullback_galoisConj A.markedChoice A'.markedChoice σ e z, ← hg']
  calc
    _ = h * (x * P.mark (dualPullback A.markedChoice A'.markedChoice e.hom t) * x⁻¹) * h⁻¹ := by
      dsimp only [t]
      group
    _ = _ := by rw [ha t, hh', ht]

private theorem weyl_of_aligns (ha : P.Aligns Q e x) {f : A.Mark ≅ A'.Mark}
    {y : ComplexGL B.n} (hf : P.Aligns Q f y) (hy : x * y⁻¹ ∈ V.dual) :
    torusMulAut (e.symm ≪≫ f).symm ∈ A'.I.Weyl := by
  refine (Q.weyl_iff _).mpr ⟨_, hy, fun z => ?_⟩
  have hr := (P.aligns_iff Q e x).mp ha (dualPullback A.markedChoice A'.markedChoice f.hom z)
  rw [dualPullback_comp] at hr
  rw [← hf z]
  refine Eq.trans ?_ hr
  group

private theorem discrepancy_eq (e : A.Mark ≅ A'.Mark) (σ : Γ) :
    A.I.discrepancy A'.I (markPoints e) σ = torusMulAut (e.symm ≪≫ GaloisConj.iso σ e).symm := by
  let f := GaloisConj.iso σ e
  apply MulEquiv.ext
  intro a
  have h (t : A'.I.T.Target) : torusMulAut (e.symm ≪≫ f).symm t =
      markPoints e ((markPoints f).symm t) := by
    exact WeylPoints.atGeom_comp' (CommGroupScheme.groupHom f.inv) (CommGroupScheme.groupHom e.hom) t
  refine Eq.trans ?_ (h a).symm
  change markPoints e (σ • (markPoints e).symm (σ⁻¹ • a)) = _
  apply congrArg (markPoints e)
  apply (markPoints f).injective
  rw [MulEquiv.apply_symm_apply]
  refine (markPoints_conj e σ _).trans ?_
  erw [MulEquiv.apply_symm_apply, smul_inv_smul]

/-- With a common Weil projection, the Galois discrepancy on geometric
points belongs to the target endoscopic Weyl group. -/
theorem discrepancy_mem (hp : P.projection = Q.projection) (he : P.SectionMatch Q e) (σ : Γ) :
    A.I.discrepancy A'.I (markPoints e) σ ∈ A'.I.Weyl := by
  obtain ⟨x, hx, ha⟩ := (P.sectionMatch_iff Q e).mp he
  obtain ⟨w,g,h,hg,hh⟩ := P.simultaneous_lifts Q hp σ
  rw [discrepancy_eq]
  refine P.weyl_of_aligns Q ha (P.aligns_conj Q ha hg hh) ?_
  have hm := V.group.mul_mem ((mem_conj_iff hx.2.1 g w).mp hg.1) (V.group.inv_mem hh.1)
  change (x * g * x⁻¹ * h⁻¹, w * w⁻¹) ∈ V.group at hm
  rw [mul_inv_cancel] at hm
  rw [show x * (h * x * g⁻¹)⁻¹ = x * g * x⁻¹ * h⁻¹ by group]
  exact hm

theorem related (hp : P.projection = Q.projection) (he : P.SectionMatch Q e)
    (hc : ∃ y, A.I.T.Carries A'.I.T y (markPoints e)) :
    A.I.Related A'.I (markPoints e) :=
  ⟨hc, P.matchesRoots Q he, P.discrepancy_mem Q hp he⟩

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
