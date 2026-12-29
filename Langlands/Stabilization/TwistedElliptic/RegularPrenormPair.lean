import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransfer
import Langlands.Endoscopy.SimultaneousTransfer.PreservedEnclosingTorus
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.Stabilization.TwistedElliptic.PrenormProof
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.CriterionRational

/-! # A special `L`-pair at a strongly regular point

Labesse, *Stable twisted trace formula: elliptic terms* (2004), proof of
Proposition III.3.4 in the strongly regular case.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer GroupScheme.GaloisPointComparison
open SpecialPrenormInner

universe u

namespace RegularPrenormPair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- `Int(x) ψ` intertwines `Ad(p θ)` with `Ad(q θ*)` for `q = x φ(p) θ*(x)⁻¹`. -/
theorem transport_intertwines (D : TwistedInnerForm θ L) (x : Geom L.group)
    (p : rationalPoints G) :
    (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom ≫
        (transport D x).hom =
      (transport D x).hom ≫ (L.actionAt (D.translate x (geometricPoint p))).hom := by
  set E := GroupScheme.baseChange (toAlgebraicClosure F)
  set x' := (geomEquiv L.group).symm x
  set p' := (geomEquiv G).symm (geometricPoint p)
  set o := (geomEquiv L.group).symm D.origin
  set q' := (geomEquiv L.group).symm (D.translate x (geometricPoint p))
  have h1 : E.map (adjointAt θ p).hom = E.map θ.hom ≫ ((overClosure G).innerIso p').hom := by
    change E.map (θ.hom ≫ (G.innerIso p).hom) =
      E.map θ.hom ≫ ((overClosure G).innerIso (rationalExtend F (AlgebraicClosure F) G p)).hom
    rw [Functor.map_comp, rationalExtend_eq_baseChangeBasePoint, baseChange_innerIso_hom]
  have hc : E.map θ.hom ≫ D.groupIso.hom =
      D.groupIso.hom ≫ E.map L.twist.hom ≫ ((overClosure L.group).innerIso o).hom :=
    congrArg Iso.hom D.compatible
  have hq : q' * rationalPoints.mapEquiv L.twistClosure x' =
      x' * (rationalPoints.mapEquiv D.groupIso p' * o) := by
    have : q' = x' * (rationalPoints.mapEquiv D.groupIso p' * o) *
        rationalPoints.mapEquiv L.twistClosure x'⁻¹ := by
      change (geomEquiv L.group).symm ((x⁻¹)⁻¹ * (geomIso D.groupIso (geometricPoint p) *
        D.origin) * geomIso L.twistClosure x⁻¹) = _
      simp only [map_mul, map_inv, inv_inv, geomIso, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply]
      rfl
    rw [this, map_inv, inv_mul_cancel_right]
  have e1 : ((overClosure L.group).innerIso x').hom ≫ E.map L.twist.hom ≫
        ((overClosure L.group).innerIso q').hom =
      E.map L.twist.hom ≫ ((overClosure L.group).innerIso o).hom ≫
        ((overClosure L.group).innerIso (rationalPoints.mapEquiv D.groupIso p')).hom ≫
          ((overClosure L.group).innerIso x').hom := by
    rw [← Category.assoc, innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom,
      ← innerIso_mul_hom, ← innerIso_mul_hom]
    congr 2
    congr 1
    exact hq.trans (mul_assoc _ _ _).symm
  change E.map (adjointAt θ p).hom ≫ D.groupIso.hom ≫ ((overClosure L.group).innerIso x').hom =
    (D.groupIso.hom ≫ ((overClosure L.group).innerIso x').hom) ≫ E.map L.twist.hom ≫
      ((overClosure L.group).innerIso q').hom
  rw [Category.assoc, e1, h1, Category.assoc, ← Category.assoc ((overClosure G).innerIso p').hom,
    innerIso_hom_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (E.map θ.hom), hc]
  simp only [Category.assoc]
  rfl

/-- The transport by `Int(x) ψ` of a Borel pair preserved by `Ad(p θ)`: a Borel pair
preserved by `Ad(q θ*)` for `q = x φ(p) θ*(x)⁻¹`. -/
def transportPair (D : TwistedInnerForm θ L) (x : Geom L.group) {p : rationalPoints G}
    (E : RegularModel.PreservedEnclosingTorus θ p) :
    L.PreservedPair (D.translate x (geometricPoint p)) where
  borel := E.borel
  torus := E.torus
  b := E.b ≫ (transport D x).hom
  t := E.t' ≫ (transport D x).hom
  pair := by
    obtain ⟨hb, ht, f, hf⟩ := E.pair
    exact ⟨hb.comp_iso _, ht.comp_iso _, f, by rw [← Category.assoc, hf]⟩
  preservesBorel := by
    have h := E.preservesBorel
    rw [Functor.mapIso_hom] at h
    rw [Category.assoc, ← transport_intertwines, ← Category.assoc, h, Category.assoc,
      SubgroupFunctor.range_iso_comp]
  preservesTorus := by
    have h := E.preservesTorus
    rw [Functor.mapIso_hom] at h
    rw [Category.assoc, ← transport_intertwines, ← Category.assoc, h, Category.assoc,
      SubgroupFunctor.range_iso_comp]

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))

/-- The points `x ψ(t(s)) x⁻¹`, for `s` a point of the enclosing torus over the algebraic
closure, lie in the torus of the transported pair. -/
theorem mem_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group) {p : rationalPoints G}
    (E : RegularModel.PreservedEnclosingTorus θ p) (s : Geom E.T.toGrp) :
    x * geomIso D.groupIso
        (GroupScheme.affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F (AlgebraicClosure F)) s) *
        x⁻¹ ∈ L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  set y := rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map E.t)
    ((baseChangeCoeffEquiv F (AlgebraicClosure F) E.T.toGrp).symm s) with hy
  have hys : geomEquiv G y = GroupScheme.affinePointsTarget E.T.toGrp E.t
      (CommAlgCat.of F (AlgebraicClosure F)) s := by
    have h := baseChangeCoeffEquiv_map F (AlgebraicClosure F) E.t
      ((baseChangeCoeffEquiv F (AlgebraicClosure F) E.T.toGrp).symm s)
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  have hmem : y ∈ (SubgroupFunctor.range
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map E.t)).carrier pt := by
    rw [SubgroupFunctor.mem_range]
    exact ⟨_, (rationalPoints.map_apply _ _).symm⟩
  rw [E.range_eq, SubgroupFunctor.mem_range] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨rationalPoints.mapEquiv (transport D x) y, ⟨w, ?_⟩, ?_⟩
  · rw [rationalPoints.mapEquiv_apply, ← hw]
    change w ≫ (E.t' ≫ (transport D x).hom).hom.hom = _
    rw [Grp.comp_hom_hom, rationalPoints.map_apply, Category.assoc]
  · rw [← geomIso_transport, ← hys]
    simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl

/-- Conversely, every point of the torus of the transported pair is `x ψ(t(s)) x⁻¹` for a
point `s` of the enclosing torus over the algebraic closure. -/
theorem exists_of_mem_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p) {g : Geom L.group}
    (hg : g ∈ L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E)) :
    ∃ s : Geom E.T.toGrp, g = geomIso (transport D x)
      (GroupScheme.affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F (AlgebraicClosure F)) s) := by
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hg
  have hmem : w ≫ E.t'.hom.hom ∈ (SubgroupFunctor.range E.t').carrier pt :=
    SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩
  rw [← E.range_eq, SubgroupFunctor.mem_range] at hmem
  obtain ⟨v, hv⟩ := hmem
  refine ⟨baseChangeCoeffEquiv F (AlgebraicClosure F) E.T.toGrp v, ?_⟩
  have h := baseChangeCoeffEquiv_map F (AlgebraicClosure F) E.t v
  rw [← h]
  change geomEquiv L.group _ = geomEquiv L.group (rationalPoints.mapEquiv (transport D x)
    ((geomEquiv G).symm (geomEquiv G (rationalPoints.map
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map E.t) v))))
  rw [MulEquiv.symm_apply_apply, rationalPoints.mapEquiv_apply]
  change _ = geomEquiv L.group
    ((v ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map E.t).hom.hom) ≫
      (transport D x).hom.hom.hom)
  rw [hv]
  congr 1

/-- Points of the torus of a preserved pair commute. -/
theorem pairTorus_commute (q : Geom L.group) (P : L.PreservedPair q) {a b : Geom L.group}
    (ha : a ∈ L.pairTorus q P) (hb : b ∈ L.pairTorus q P) : Commute a b := by
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hb
  let : IsCommMonObj P.torus.toGrp.X := P.torus.comm
  have h : Commute v w := mul_comm v w
  exact (h.map (rationalPoints.map P.t)).map (geomEquiv L.group).toMonoidHom

open InnerFormTransport in
/-- `Ad(q θ*)` on geometric points. -/
theorem geomIso_actionAt (q g : Geom L.group) :
    geomIso (L.actionAt q) g = q * geomAut L.twist g * q⁻¹ := by
  change geomIso (L.twistClosure ≪≫
    (overClosure L.group).innerIso ((geomEquiv L.group).symm q)) g = _
  rw [geomIso_trans, geomIso_innerIso]
  rfl

/-- `Ad(q θ*)` preserves the torus of a preserved pair. -/
theorem actionAt_mem_pairTorus (q : Geom L.group) (P : L.PreservedPair q) {g : Geom L.group}
    (hg : g ∈ L.pairTorus q P) : geomIso (L.actionAt q) g ∈ L.pairTorus q P := by
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hg
  have hmem : w ≫ (P.t ≫ (L.actionAt q).hom).hom.hom ∈
      (SubgroupFunctor.range (P.t ≫ (L.actionAt q).hom)).carrier pt :=
    SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩
  rw [P.preservesTorus, SubgroupFunctor.mem_range] at hmem
  obtain ⟨v, hv⟩ := hmem
  refine ⟨_, ⟨v, hv⟩, ?_⟩
  change geomEquiv L.group (w ≫ (P.t ≫ (L.actionAt q).hom).hom.hom) =
    geomEquiv L.group (rationalPoints.mapEquiv (L.actionAt q)
      ((geomEquiv L.group).symm (geomEquiv L.group (w ≫ P.t.hom.hom))))
  rw [MulEquiv.symm_apply_apply, rationalPoints.mapEquiv_apply, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

/-- Points over the algebraic closure fixed by `Ad(q θ*)` lie in the transported torus. -/
theorem fixed_mem_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p)
    (y : rationalPoints (overClosure L.group))
    (hy : y ∈ (endomorphismFixedSubgroup
      (L.actionAt (D.translate x (geometricPoint p))).hom).carrier pt) :
    geomEquiv L.group y ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  set T := transport D x
  set h := y ≫ T.inv.hom.hom with hh
  have hyh : h ≫ T.hom.hom.hom = y := by
    rw [hh, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id]
    exact Category.comp_id y
  have key : ((GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom).hom.hom ≫
      T.hom.hom.hom =
        T.hom.hom.hom ≫ (L.actionAt (D.translate x (geometricPoint p))).hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, transport_intertwines]
  have hti : T.hom.hom.hom ≫ T.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id]
    rfl
  have hy' : y ≫ (L.actionAt (D.translate x (geometricPoint p))).hom.hom.hom = y := hy
  have hfix : h ∈ (endomorphismFixedSubgroup
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (adjointAt θ p)).hom).carrier pt := by
    change h ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom).hom.hom = h
    calc _ = h ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom).hom.hom ≫
          T.hom.hom.hom ≫ T.inv.hom.hom := by rw [hti, Category.comp_id]
      _ = (h ≫ T.hom.hom.hom) ≫ (L.actionAt (D.translate x (geometricPoint p))).hom.hom.hom ≫
          T.inv.hom.hom := by
        rw [← Category.assoc _ T.hom.hom.hom, key]
        simp only [Category.assoc]
      _ = h := by rw [hyh, ← Category.assoc, hy']
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (E.fixed_le pt hfix)
  refine ⟨y, ⟨w, ?_⟩, rfl⟩
  change w ≫ (E.t' ≫ T.hom).hom.hom = y
  rw [Grp.comp_hom_hom, ← Category.assoc, hw, hyh]

/-- Galois conjugation of a point of a group over the ground field commutes with a
homomorphism defined over the ground field. -/
theorem smul_affinePointsTarget {T H : GroupScheme (Spec (CommRingCat.of F))} (t : T ⟶ H)
    (σ : Gal F) (s : Geom T) :
    σ • T.affinePointsTarget t (CommAlgCat.of F (AlgebraicClosure F)) s =
      T.affinePointsTarget t (CommAlgCat.of F (AlgebraicClosure F)) (σ • s) :=
  DFunLike.congr_fun (T.affinePointsTarget_naturality t (CommAlgCat.ofHom σ.toAlgHom)) s

/-- When the translated cochain takes values in the transported torus, that torus is
Galois stable. -/
theorem smul_mem_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p)
    (hx : ∀ σ, D.translatedCochain x σ ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E))
    (σ : Gal F) {g : Geom L.group}
    (hg : g ∈ L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E)) :
    σ • g ∈ L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  obtain ⟨s, rfl⟩ := exists_of_mem_pairTorus D x E hg
  have h := geomIso_transport_smul D x σ
    (GroupScheme.affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F (AlgebraicClosure F)) s)
  rw [smul_affinePointsTarget] at h
  have e : σ • geomIso (transport D x)
      (GroupScheme.affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F (AlgebraicClosure F)) s) =
      (D.translatedCochain x σ)⁻¹ * geomIso (transport D x)
        (GroupScheme.affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F (AlgebraicClosure F))
          (σ • s)) * D.translatedCochain x σ := by
    rw [h]
    group
  rw [e]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hx σ)) ?_) (hx σ)
  rw [geomIso_transport]
  exact mem_pairTorus D x E (σ • s)

/-- Central geometric points lie in the transported torus. -/
theorem central_mem_pairTorus [CharZero F] (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p) {z : Geom L.group}
    (hz : IsCentralPoint z) :
    z ∈ L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  have hc : (geomEquiv L.group).symm z ∈ (center (overClosure L.group)).carrier pt := by
    let e : Over.mk (toAlgebraicClosure F) ≅
        (Over.map (toAlgebraicClosure F)).obj (Over.mk (𝟙 _)) :=
      Over.isoMk (Iso.refl _) (by simp)
    have hz' : z = e.hom ≫ baseChangePointsEquiv (toAlgebraicClosure F) L.group (Over.mk (𝟙 _))
        ((geomEquiv L.group).symm z) := by
      conv_lhs => rw [← (geomEquiv L.group).apply_symm_apply z]
      rfl
    change _ ∈ (center ((GroupScheme.baseChange (toAlgebraicClosure F)).obj L.group)).carrier _
    rw [center_baseChange, SubgroupFunctor.mem_baseChange]
    have h2 := (center L.group).comp_mem e.inv hz
    rw [hz', ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
    exact h2
  have hr := (maximalTorusCentralizer _ _ L.reductiveClosure _ _
    (transportPair D x E).pair.2.1).le pt
    (center_le_torusCentralizer (transportPair D x E).t pt hc)
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hr
  exact ⟨_, ⟨w, hw⟩, MulEquiv.apply_symm_apply _ _⟩

variable [CharZero F]

/-- The neutral component of the centralizer of `q θ*` lies in the transported torus. -/
theorem connectedPoints_le_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p) :
    L.connectedPoints (D.translate x (geometricPoint p)) ≤
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  rintro _ ⟨y, ⟨w, rfl⟩, rfl⟩
  apply fixed_mem_pairTorus D x E
  apply (full L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm (D.translate x (geometricPoint p)))).represents.2.le pt
  exact SubgroupFunctor.mem_range.mpr ⟨w ≫ (identityComponentι _).hom.hom, by
    rw [Category.assoc]
    rfl⟩

/-- The stable centralizer of `q θ*` lies in the transported torus. -/
theorem I_le_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p) :
    L.I (D.translate x (geometricPoint p)) ≤
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  rintro _ ⟨y, ⟨w, rfl⟩, rfl⟩
  apply fixed_mem_pairTorus D x E
  exact (stableCentralizer L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm (D.translate x (geometricPoint p)))).2.2.2.1 pt
    (SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩)

/-- `J_q` is the transported torus. -/
theorem J_eq_pairTorus (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p) :
    L.J (D.translate x (geometricPoint p)) =
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  rw [(prenorm L).1 _ (transportPair D x E)]
  exact sup_eq_right.mpr (connectedPoints_le_pairTorus D x E)

/-- The `L`-pair at `q = x φ(p) θ*(x)⁻¹` with cochain `x u_σ σ(x)⁻¹`, when that cochain
takes values in the transported torus. -/
def regularPair (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (x : Geom L.group)
    {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p)
    (hx : ∀ σ, D.translatedCochain x σ ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E)) : LPair D where
  point := D.translate x (geometricPoint p)
  quasiSemisimple := ⟨transportPair D x E⟩
  a := D.translatedCochain x
  continuous := D.translatedCochain_isLocallyConstant x
  mem σ := Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem (transportPair D x E) (hx σ))
  defect_eq := D.defect_translatedCochain x
  descent := ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p) x).mp ⟨p, rfl⟩

/-- The pair `regularPair` is a prenorm for `p θ`. -/
theorem regularPair_isPrenorm (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (x : Geom L.group) {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p)
    (hx : ∀ σ, D.translatedCochain x σ ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E)) :
    (regularPair hG D x E hx).IsPrenorm p :=
  ⟨x, rfl, rfl⟩

/-- The pair `regularPair` is special. -/
theorem regularPair_special (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (x : Geom L.group) {p : rationalPoints G} (E : RegularModel.PreservedEnclosingTorus θ p)
    (hx : ∀ σ, D.translatedCochain x σ ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E)) :
    (regularPair hG D x E hx).Special := by
  set q := D.translate x (geometricPoint p) with hq
  set P := transportPair D x E
  have hJ : L.J q = L.pairTorus q P := J_eq_pairTorus D x E
  have hsmul : ∀ (σ : Gal F) (g : Geom L.group), g ∈ L.pairTorus q P →
      σ • g ∈ L.pairTorus q P := fun σ g hg => smul_mem_pairTorus D x E hx σ hg
  refine ⟨⟨⟨P⟩, fun σ t => ?_, fun σ => ?_⟩, fun σ => ⟨1, (L.I q).one_mem, fun t ht => ?_⟩⟩
  · change σ • t ∈ L.J q ↔ t ∈ L.J q
    rw [hJ]
    refine ⟨fun h => ?_, hsmul σ t⟩
    have h' := hsmul σ⁻¹ _ h
    rwa [← mul_smul, inv_mul_cancel, one_smul] at h'
  · change q * (σ • q)⁻¹ ∈ L.centerJ q
    have hd : σ • q = D.z σ * (geomChart L.twist).conj (D.translatedCochain x σ) q :=
      (regularPair hG D x E hx).descent σ
    have e : q * (σ • q)⁻¹ = geomIso (L.actionAt q) (D.translatedCochain x σ)⁻¹ *
        D.translatedCochain x σ * (D.z σ)⁻¹ := by
      rw [hd, geomIso_actionAt]
      change q * (D.z σ * ((D.translatedCochain x σ)⁻¹ * q *
        geomAut L.twist (D.translatedCochain x σ)))⁻¹ = _
      rw [map_inv]
      group
    have hmem : q * (σ • q)⁻¹ ∈ L.pairTorus q P := by
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (actionAt_mem_pairTorus q P (Subgroup.inv_mem _ (hx σ))) (hx σ))
        (Subgroup.inv_mem _ (central_mem_pairTorus D x E (D.z_central σ)))
    refine ⟨hJ ▸ hmem, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
    rw [hJ] at hg
    exact (pairTorus_commute q P hg hmem).eq
  · change D.translatedCochain x σ * t * (D.translatedCochain x σ)⁻¹ = 1 * t * 1⁻¹
    rw [(pairTorus_commute q P (hx σ) (I_le_pairTorus D x E ht)).eq]
    group

end RegularPrenormPair

end Langlands.Stabilization.TwistedElliptic
