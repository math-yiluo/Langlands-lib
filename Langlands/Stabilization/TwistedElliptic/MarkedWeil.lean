import Langlands.Stabilization.TwistedElliptic.MarkedLift
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGalois
import Langlands.Stabilization.TwistedElliptic.EndoscopicLift
import Langlands.Stabilization.Elliptic.PairCocycleProof

/-! # Matching the Weil lifts modulo the full dual torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot WeylPoints Elliptic
  Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter GaloisH1
  Endoscopy.TransferFactor Multiplicative

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]
local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem act_inv {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (σ : Γ) (z : TorusDualPoints a) : PairLift.act a σ (PairLift.act a σ⁻¹ z) = z := by
  refine MonoidHom.ext fun v => ?_
  unfold PairLift.act
  rw [inv_inv]
  change z (ofAdd (torusAction a σ (torusAction a σ⁻¹ v.toAdd))) = z v
  rw [torusAction_apply_inv]
  rfl

variable [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L} {e : A.Mark ≅ A'.Mark}

private theorem act_norm (A : EllipticEndoscopy L) (σ : Γ) (z : TorusDualPoints A.markedChoice) :
    PairLift.act A.E.torus.choice σ
      (dualPullback A.E.torus.choice A.markedChoice (geomTorusMap A.E.torus.norm) z) =
    dualPullback A.E.torus.choice A.markedChoice (geomTorusMap A.E.torus.norm)
      (PairLift.act A.markedChoice σ z) := by
  refine MonoidHom.ext fun v => ?_
  exact congrArg (fun t => z (ofAdd t))
    (EndoscopicTorus.latticeAction_comp (S := A.E.torus.R.T) (U := A.E.torus.coinv)
      A.E.torus.norm σ⁻¹ v.toAdd).symm

private theorem discrepancy_source (hr : A.I.Related A'.I (markPoints e)) (σ : Γ) :
    torusMulAut (GaloisConj.iso σ e ≪≫ e.symm).symm ∈ A.I.Weyl := by
  have he : torusMulAut (GaloisConj.iso σ e ≪≫ e.symm) =
      A'.I.discrepancy A.I (markPoints e).symm σ := by
    apply MulEquiv.ext
    intro a
    refine (WeylPoints.atGeom_comp' (CommGroupScheme.groupHom (GaloisConj.iso σ e).hom)
      (CommGroupScheme.groupHom e.inv) a).trans ?_
    change (markPoints e).symm (markPoints (GaloisConj.iso σ e) a) =
      (markPoints e).symm (σ • markPoints e (σ⁻¹ • a))
    exact congrArg (markPoints e).symm (by
      simpa only [smul_inv_smul] using markPoints_conj e σ (σ⁻¹ • a))
  change (torusMulAut (GaloisConj.iso σ e ≪≫ e.symm))⁻¹ ∈ A.I.Weyl
  rw [he]
  exact inv_mem (hr.symm.2.2 σ)

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x g h : ComplexGL B.n} {w : W}

private theorem galois_lift (w : W) :
    ∃ g, P.target.LiftsAction A.markedChoice w (P.projection w) g := by
  obtain ⟨s,_,hs⟩ := U.split
  refine P.target.exists_liftsAction _ w _ ⟨(s w).1,?_⟩ rfl
  rw [show ((s w).1,w) = s w from Prod.ext rfl (hs w).2.symm]
  exact (hs w).1

omit [TopologicalSpace W] in
private theorem ratio_mem (hg : (g,w) ∈ B.group) (hh : (h,w) ∈ B.group) :
    g * h⁻¹ ∈ B.dual := by
  have r := B.group.mul_mem hg (B.group.inv_mem hh)
  change (g * h⁻¹,w * w⁻¹) ∈ B.group at r
  rwa [mul_inv_cancel] at r

/-- An endoscopic lift giving the Galois action on the marking also gives the
Galois action on the full ambient torus. -/
theorem full_action (hP : P.AmbientMarking)
    (hg : P.target.LiftsAction A.markedChoice w (P.projection w) g)
    (z : TorusDualPoints A.E.torus.choice) :
    g * P.fullMark z * g⁻¹ = P.fullMark (PairLift.act A.E.torus.choice (P.projection w) z) := by
  obtain ⟨d,hd,hact⟩ := P.ambient.exists_liftsAction A.E.torus.choice w (P.projection w)
    ⟨g,U.le hg.1⟩ rfl
  have hd' (t) : d * P.mark t * d⁻¹ = P.mark (PairLift.act A.markedChoice (P.projection w) t) := by
    rw [hP.norm, hP.norm, ← act_norm]
    exact hact _
  have hmem : g * d⁻¹ ∈ P.fullMark.range := by
    rw [← hP.centralizer]
    refine ⟨ratio_mem (U.le hg.1) hd, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t,rfl⟩
    let a := PairLift.act A.markedChoice (P.projection w)⁻¹ t
    have ed : d * P.mark a * d⁻¹ = P.mark t := (hd' a).trans (congrArg P.mark (act_inv _ _ _))
    have eg : g * P.mark a * g⁻¹ = P.mark t :=
      (hg.2 a).trans (congrArg P.mark (act_inv A.markedChoice (P.projection w) t))
    calc
      _ = (g * P.mark a * g⁻¹) * (g * d⁻¹) := by rw [eg]
      _ = g * d⁻¹ * (d * P.mark a * d⁻¹) := by group
      _ = _ := by rw [ed]
  obtain ⟨t,ht⟩ := hmem
  have he : g = P.fullMark t * d := by rw [ht]; group
  rw [he]
  calc
    _ = P.fullMark t * (d * P.fullMark z * d⁻¹) * (P.fullMark t)⁻¹ := by group
    _ = _ := by
      rw [show d * P.fullMark z * d⁻¹ = P.fullMark (PairLift.act A.E.torus.choice (P.projection w) z)
          from hact z, ((Commute.all t (PairLift.act A.E.torus.choice (P.projection w) z)).map P.fullMark).eq,
          mul_inv_cancel_right]

private theorem corrected_action (hr : A.I.Related A'.I (markPoints e))
    (hg : P.target.LiftsAction A.markedChoice w (P.projection w) g) :
    ∃ k, (k,w) ∈ U.group ∧ ∀ z,
      k * P.mark (dualPullback A.markedChoice A'.markedChoice e.hom z) * k⁻¹ =
      P.mark (dualPullback A.markedChoice A'.markedChoice e.hom
        (PairLift.act A'.markedChoice (P.projection w) z)) := by
  let σ := P.projection w
  let f := GaloisConj.iso σ e
  obtain ⟨d,hd,hd'⟩ := (P.weyl_iff _).mp (discrepancy_source hr σ)
  refine ⟨d⁻¹ * g, ?_, fun z => ?_⟩
  · have hk := U.group.mul_mem (U.group.inv_mem hd) hg.1
    change (d⁻¹ * g, (1 : W)⁻¹ * w) ∈ U.group at hk
    rwa [inv_one,one_mul] at hk
  let t := PairLift.act A'.markedChoice σ z
  have ht : dualPullback A.markedChoice A'.markedChoice f.hom t =
      PairLift.act A.markedChoice σ (dualPullback A.markedChoice A'.markedChoice e.hom z) := by
    rw [dualPullback_galoisConj A.markedChoice A'.markedChoice σ e t]
    have he : t.comp (torusAction A'.markedChoice σ).toAddMonoidHom.toMultiplicative = z := by
      have h := act_inv A'.markedChoice σ⁻¹ z
      unfold PairLift.act at h
      rw [inv_inv] at h
      exact h
    rw [he]
    rfl
  have hd'' := hd' (dualPullback A.markedChoice A'.markedChoice e.hom t)
  rw [dualPullback_comp] at hd''
  change d * _ * d⁻¹ = P.mark (dualPullback A.markedChoice A'.markedChoice
    ((f.hom ≫ e.inv) ≫ e.hom) t) at hd''
  rw [Category.assoc, e.inv_hom_id, Category.comp_id, ht] at hd''
  have h := (hg.2 (dualPullback A.markedChoice A'.markedChoice e.hom z)).trans hd''.symm
  calc
    _ = d⁻¹ * (g * P.mark (dualPullback A.markedChoice A'.markedChoice e.hom z) * g⁻¹) * d :=
      by group
    _ = _ := by rw [h]; dsimp only [t, σ]; group

/-- A value of the difference of the lifts, measured in the target full torus.
The target lift acts by Galois on that torus. -/
def IsWeilDifference (U : EndoscopicDatum B b) (x : ComplexGL B.n) (w : W)
    (u : TorusDualPoints A'.E.torus.choice) : Prop :=
  ∃ g h, (g,w) ∈ U.group ∧ (h,w) ∈ V.group ∧
    (∀ z, h * Q.fullMark z * h⁻¹ = Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection w) z)) ∧
    Q.fullMark u = x * g * x⁻¹ * h⁻¹

omit [TopologicalSpace W] in
private theorem conj_lift {G : Subgroup (ComplexGL B.n × W)} (hx : (x,(1 : W)) ∈ G)
    (hg : (g,w) ∈ G) : (x * g * x⁻¹,w) ∈ G := by
  have h := G.mul_mem (G.mul_mem hx hg) (G.inv_mem hx)
  change (x * g * x⁻¹,1 * w * 1⁻¹) ∈ G at h
  rwa [one_mul,inv_one,mul_one] at h

/-- The Weyl discrepancy allows simultaneous lifts for every Weil element. -/
theorem exists_weilDifference (hQ : Q.AmbientMarking) (hp : P.projection = Q.projection)
    (hr : A.I.Related A'.I (markPoints e)) (hx : x ∈ B.dual) (ha : P.Aligns Q e x) (w : W) :
    ∃ u, Q.IsWeilDifference U x w u := by
  obtain ⟨g,hg⟩ := P.galois_lift w
  obtain ⟨k,hk,hd⟩ := P.corrected_action hr hg
  obtain ⟨h,hh⟩ := Q.galois_lift w
  have hk' : (x * k * x⁻¹,w) ∈ B.group := conj_lift hx (U.le hk)
  have hmem : x * k * x⁻¹ * h⁻¹ ∈ Q.fullMark.range := by
    rw [← hQ.centralizer]
    refine ⟨ratio_mem hk' (V.le hh.1), Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t,rfl⟩
    let a := PairLift.act A'.markedChoice (Q.projection w)⁻¹ t
    have eh : h * Q.mark a * h⁻¹ = Q.mark t :=
      (hh.2 a).trans (congrArg Q.mark (act_inv A'.markedChoice (Q.projection w) t))
    have ek : x * k * x⁻¹ * Q.mark a * (x * k * x⁻¹)⁻¹ = Q.mark t := by
      rw [← ha a]
      calc
        _ = x * (k * P.mark (dualPullback A.markedChoice A'.markedChoice e.hom a) * k⁻¹) *
            x⁻¹ := by group
        _ = _ := by rw [hd, DFunLike.congr_fun hp w, ha, show PairLift.act A'.markedChoice (Q.projection w) a = t from
          act_inv A'.markedChoice (Q.projection w) t]
    calc
      _ = (x * k * x⁻¹ * Q.mark a * (x * k * x⁻¹)⁻¹) * (x * k * x⁻¹ * h⁻¹) := by rw [ek]
      _ = x * k * x⁻¹ * h⁻¹ * (h * Q.mark a * h⁻¹) := by group
      _ = _ := by rw [eh]
  obtain ⟨u,hu⟩ := hmem
  exact ⟨u,k,h,hk,hh.1,Q.full_action hQ hh,hu⟩

/-- Multiplying representatives over two Weil elements gives the cocycle product
as a representative over their product. -/
theorem weilDifference_mul {v : W} {s t : TorusDualPoints A'.E.torus.choice}
    (hs : Q.IsWeilDifference U x v s) (ht : Q.IsWeilDifference U x w t) :
    Q.IsWeilDifference U x (v * w) (s * PairLift.act A'.E.torus.choice (Q.projection v) t) := by
  obtain ⟨g,h,hg,hh,ha,hs⟩ := hs
  obtain ⟨k,l,hk,hl,hb,ht⟩ := ht
  refine ⟨g * k, h * l, U.group.mul_mem hg hk, V.group.mul_mem hh hl, fun z => ?_, ?_⟩
  · rw [map_mul, PairLift.act_mul, ← ha, ← hb]
    group
  · rw [map_mul, ← ha, hs, ht]
    group

private theorem mark_centralizer :
    V.dual ⊓ Subgroup.centralizer (Q.mark.range : Set (ComplexGL B.n)) = Q.mark.range := by
  have h := (Q.target.model.isDual A'.markedChoice).2.2.2.1
  rw [Q.target.dual_eq] at h
  exact h

/-- Inside the full torus, membership in the endoscopic group is precisely
membership in the marked torus. -/
theorem mem_mark_iff (hQ : Q.AmbientMarking) (hx : x ∈ Q.fullMark.range) :
    x ∈ Q.mark.range ↔ x ∈ V.dual := by
  rw [← hQ.centralizer] at hx
  rw [← Q.mark_centralizer, Subgroup.mem_inf]
  exact and_iff_left hx.2

private theorem endo_ratio (hg : (g,w) ∈ V.group) (hh : (h,w) ∈ V.group) :
    g * h⁻¹ ∈ V.dual := by
  have r := V.group.mul_mem hg (V.group.inv_mem hh)
  change (g * h⁻¹,w * w⁻¹) ∈ V.group at r
  rwa [mul_inv_cancel] at r

private theorem ratio_mark (hQ : Q.AmbientMarking) (hg : (g,w) ∈ V.group) (hh : (h,w) ∈ V.group)
    (ha : ∀ z, g * Q.fullMark z * g⁻¹ = Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection w) z))
    (hb : ∀ z, h * Q.fullMark z * h⁻¹ = Q.fullMark (PairLift.act A'.E.torus.choice (Q.projection w) z)) :
    g * h⁻¹ ∈ Q.mark.range := by
  rw [← Q.mark_centralizer]
  refine ⟨endo_ratio hg hh, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨t,rfl⟩
  rw [hQ.norm]
  let u := dualPullback A'.E.torus.choice A'.markedChoice (geomTorusMap A'.E.torus.norm) t
  let a := PairLift.act A'.E.torus.choice (Q.projection w)⁻¹ u
  have hg' : g * Q.fullMark a * g⁻¹ = Q.fullMark u :=
    (ha a).trans (congrArg Q.fullMark (act_inv _ _ _))
  have hh' : h * Q.fullMark a * h⁻¹ = Q.fullMark u :=
    (hb a).trans (congrArg Q.fullMark (act_inv _ _ _))
  calc
    _ = (g * Q.fullMark a * g⁻¹) * (g * h⁻¹) := by rw [hg']
    _ = g * h⁻¹ * (h * Q.fullMark a * h⁻¹) := by group
    _ = _ := by rw [hh']

private theorem conj_mark (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x)
    (hg : g ∈ U.dual) (hc : x * g * x⁻¹ ∈ Q.fullMark.range) :
    x * g * x⁻¹ ∈ Q.mark.range := by
  rw [← hQ.centralizer] at hc
  apply ((P.aligns_iff_range Q x).mp ⟨e,ha⟩ g).mp
  rw [← P.mark_centralizer]
  refine ⟨hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro t ht
  have ht' := ((P.aligns_iff_range Q x).mp ⟨e,ha⟩ t).mp ht
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ ht'
  apply (MulAut.conj x).injective
  rw [map_mul, map_mul]
  exact he

/-- For a fixed alignment the value is unique modulo the marked target torus. -/
theorem weilDifference_unique (hQ : Q.AmbientMarking) (ha : P.Aligns Q e x)
    {s t : TorusDualPoints A'.E.torus.choice} (hs : Q.IsWeilDifference U x w s)
    (ht : Q.IsWeilDifference U x w t) : Q.fullMark (s * t⁻¹) ∈ Q.mark.range := by
  obtain ⟨g,h,hg,hh,h₁,hs⟩ := hs
  obtain ⟨k,l,hk,hl,h₂,ht⟩ := ht
  have hm := Q.ratio_mark hQ hh hl h₁ h₂
  have hm' : h * l⁻¹ ∈ Q.fullMark.range := by
    obtain ⟨u,hu⟩ := hm
    exact ⟨_, (hQ.norm u).symm.trans hu⟩
  have he : x * (g * k⁻¹) * x⁻¹ = Q.fullMark s * (h * l⁻¹) * (Q.fullMark t)⁻¹ := by
    rw [hs,ht]
    group
  have hc : x * (g * k⁻¹) * x⁻¹ ∈ Q.fullMark.range := by
    rw [he]
    exact mul_mem (mul_mem ⟨s,rfl⟩ hm') (inv_mem ⟨t,rfl⟩)
  have hgk := P.conj_mark Q hQ ha (endo_ratio hg hk) hc
  obtain ⟨a,ha'⟩ := hm'
  have hcomm : Q.fullMark s * (h * l⁻¹) = h * l⁻¹ * Q.fullMark s := by
    rw [← ha']
    exact ((Commute.all s a).map Q.fullMark).eq
  rw [he,hcomm,mul_assoc, Subgroup.mul_mem_cancel_left _ hm] at hgk
  erw [map_mul,map_inv Q.fullMark t]
  exact hgk

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
