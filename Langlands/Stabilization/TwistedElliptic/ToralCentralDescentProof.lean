import Langlands.Stabilization.TwistedElliptic.ToralCentralDescent
import Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Toral stabilizers and central descent -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy Endoscopy.SimultaneousTransfer Centralizer
open InnerFormTransport PrenormTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (Y : EndoscopicTorus L)

omit [NumberField F] in
private theorem cover_fixed (a : TwistedElliptic.Geom Y.Usc.toGrp) :
    geomAut L.twist (onPoints (Y.j ≫ Y.R.r ≫ Y.R.t) a) =
      onPoints (Y.j ≫ Y.R.r ≫ Y.R.t) a := by
  have hj : Y.j ≫ Y.twistSc.hom = Y.j := by
    apply GroupScheme.hom_ext_points
    intro V w
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact (Y.fixedSc V (w ≫ Y.j.hom.hom)).mp (SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩)
  have he : (Y.j ≫ Y.R.r ≫ Y.R.t) ≫ L.twist.hom = Y.j ≫ Y.R.r ≫ Y.R.t := by
    rw [Y.R.r_spec, Category.assoc, Category.assoc, ← Y.lifts, ← Category.assoc Y.R.tsc,
      ← Y.restrictsSc, ← Category.assoc Y.j, ← Category.assoc Y.j, hj, Category.assoc]
  rw [geomAut_apply]
  change onPoints L.twist.hom (onPoints _ a) = _
  rw [← StableIndexCount.onPoints_comp, he]

private theorem cover_mem_I {r : TwistedElliptic.Geom L.group}
    (hr : r ∈ Y.incl.range) (a : TwistedElliptic.Geom Y.Usc.toGrp) :
    onPoints (Y.j ≫ Y.R.r ≫ Y.R.t) a ∈ L.I r := by
  let ψ := Y.j ≫ Y.R.r ≫ Y.R.t
  let v := (geomEquiv L.group).symm r
  let C := full L.reductiveClosure L.twistClosure v
  let ψ' := (GroupScheme.baseChange (toAlgebraicClosure F)).map ψ
  have ht : IsTorus (overClosure Y.Usc.toGrp) := Y.torusUsc.baseChange
  have := ht.isConnectedReductive_of_fieldSplitting.smooth
  have := ht.connectedSpace
  have : IsReduced (overClosure Y.Usc.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure Y.Usc.toGrp).X.hom
  have hle : SubgroupFunctor.range ψ' ≤ SubgroupFunctor.range C.hom := by
    apply SubgroupFunctor.range_le_of_algClosed_points C.closed
    intro z hz
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    change rationalPoints.map ψ' x ∈ (SubgroupFunctor.range
      (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm r)).hom).carrier _
    rw [StableIndexCount.mem_full_iff, constantPoint_self, mul_inv_eq_iff_eq_mul,
      ← (geomEquiv L.group).injective.eq_iff, map_mul, map_mul, MulEquiv.apply_symm_apply]
    have h : r * geomAut L.twist (onPoints ψ (geomEquiv Y.Usc.toGrp x)) =
        onPoints ψ (geomEquiv Y.Usc.toGrp x) * r := by
      unfold ψ
      rw [Y.cover_fixed, StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp]
      obtain ⟨w,rfl⟩ := hr
      change Y.incl w * Y.incl _ = Y.incl _ * Y.incl w
      rw [← map_mul, mul_comm, map_mul]
    have e : geomEquiv L.group (rationalPoints.map ψ' x) =
        onPoints ψ (geomEquiv Y.Usc.toGrp x) :=
      GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) ψ x
    rw [← e, geomAut, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨f, hf⟩ := C.represents.exists_comp_eq ψ' (by rw [← C.represents.2]; exact hle)
  have hfac : IdentityComponent.factor C.group f ≫ (identityComponentι C.group ≫ C.hom) = ψ' := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hf]
  have hs : SubgroupFunctor.range ψ' ≤ SubgroupFunctor.range (L.stableInclusion r) := by
    rw [← hfac]
    exact (SubgroupFunctor.range_comp_le _ _).trans
      (neutral_le_stable L.reductiveClosure L.twistClosure v)
  let x := (geomEquiv Y.Usc.toGrp).symm a
  refine ⟨rationalPoints.map ψ' x, SubgroupFunctor.mem_range.mp
    (hs _ (SubgroupFunctor.mem_range.mpr ⟨x,rfl⟩)), ?_⟩
  exact (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) ψ x).trans
    (congrArg (onPoints ψ) ((geomEquiv Y.Usc.toGrp).apply_symm_apply a))

/-- Every element of the ambient torus stabilizing its point under twisted
conjugation belongs to the stable centralizer of that point. -/
theorem toral_stabilizer_mem_I {r t : TwistedElliptic.Geom L.group} (hr : r ∈ Y.incl.range)
    (ht : t ∈ Y.incl.range) (he : (geomChart L.twist).conj t r = r) : t ∈ L.I r := by
  obtain ⟨P,_⟩ := Y.exists_preserved_pair hr
  have hi := specialCentre L r ⟨P⟩
  have ht' : geomAut L.twist t = t := by
    change t⁻¹ * r * geomAut L.twist t = r at he
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
    apply mul_left_cancel (a := r)
    rw [he]
    obtain ⟨v,rfl⟩ := hr
    obtain ⟨u,rfl⟩ := ht
    rw [← map_mul, mul_comm, map_mul]
  rw [geomAut_apply] at ht'
  obtain ⟨x,hx⟩ := SubgroupFunctor.mem_range.mp ((Y.fixed _ t).mpr ⟨ht,ht'⟩)
  obtain ⟨a,ha⟩ := fixedTorusGeneration Y x
  change onPoints Y.i x = t at hx
  rw [hx] at ha
  let w := onPoints (Y.j ≫ Y.R.r ≫ Y.R.t) a
  have hw : w ∈ L.I r := Y.cover_mem_I hr a
  have hz : t * w⁻¹ ∈ L.centerJ r := by
    refine ⟨(L.J r).mul_mem ?_ ((L.J r).inv_mem (hi.1 hw)),fun z _ => ?_⟩
    · rw [Y.J_eq_sup hr]
      exact (show Y.incl.range ≤ L.I r ⊔ Y.incl.range from le_sup_right) ht
    · exact (commute_of_isCentralPoint ha z).symm.eq
  have h := hi.2.2.2 _ hz (by
    rw [TwistedSpace.conj_mul, he, hi.2.1 _ ((L.I r).inv_mem hw)])
  simpa only [inv_mul_cancel_right] using (L.I r).mul_mem h hw

end EndoscopicTorus

namespace ToralCentralDescent

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

theorem of_special {q : Geom L.group} (hs : D.IsSpecialPoint q) (σ : Gal F) :
    ∃ a ∈ L.centerJ q, σ • q = D.z σ * (geomChart L.twist).conj a q := by
  obtain ⟨A,rfl,hA⟩ := hs
  obtain ⟨c,hc,a,ha,h⟩ := A.special_decomposition specialCentre hA σ
  refine ⟨a,ha,?_⟩
  rw [A.descent σ, h, TwistedSpace.conj_mul,
    (specialCentre L _ A.quasiSemisimple).2.1 _ hc]

omit [NumberField F] in
private theorem translate {q a : Geom L.group} {σ : Gal F}
    (he : σ • q = D.z σ * (geomChart L.twist).conj a q) (y : Geom L.group) :
    σ • (geomChart L.twist).conj y q = D.z σ *
      (geomChart L.twist).conj (y⁻¹ * a * (σ • y)) ((geomChart L.twist).conj y q) := by
  change σ • q = D.z σ * (a⁻¹ * q * geomAut L.twist a) at he
  change σ • (y⁻¹ * q * geomAut L.twist y) =
    D.z σ * ((y⁻¹ * a * (σ • y))⁻¹ * (y⁻¹ * q * geomAut L.twist y) *
      geomAut L.twist (y⁻¹ * a * (σ • y)))
  rw [smul_mul', smul_mul', smul_inv', smul_geomAut, he, ← mul_assoc,
    ← (commute_of_isCentralPoint (D.z_central σ) (σ • y)⁻¹).eq, map_mul, map_mul, map_inv]
  group

private theorem inner_of_factor {M : Type*} [Group M] (y w u t z : M)
    (hw : w = u * t) (ht : t * (y⁻¹ * z * y) = y⁻¹ * z * y * t) :
    (y * u * y⁻¹) * z * (y * u * y⁻¹)⁻¹ =
      (y * w * y⁻¹) * z * (y * w * y⁻¹)⁻¹ := by
  rw [hw]
  calc
    _ = y * u * (y⁻¹ * z * y * t) * t⁻¹ * u⁻¹ * y⁻¹ := by group
    _ = _ := by rw [← ht]; group

private theorem inner {q r y : Geom L.group} (hs : D.IsSpecialPoint q)
    (Y : EndoscopicTorus L) (hy : (geomChart L.twist).conj y q = r)
    (hr : r ∈ Y.incl.range) (σ : Gal F) (hu : y⁻¹ * (σ • y) ∈ Y.incl.range)
    (hb : ∃ b ∈ L.centerJ r, σ • r = D.z σ * (geomChart L.twist).conj b r) :
    ∃ c ∈ L.I q, ∀ z ∈ L.I q,
      ((σ • y) * y⁻¹) * z * ((σ • y) * y⁻¹)⁻¹ = c * z * c⁻¹ := by
  obtain ⟨a,ha,hea⟩ := of_special hs σ
  obtain ⟨b,hb,heb⟩ := hb
  obtain ⟨P,_⟩ := Y.exists_preserved_pair hr
  have hi := specialCentre L r ⟨P⟩
  have hq : L.I q ≤ L.J q := by
    obtain ⟨A,rfl,_⟩ := hs
    exact (specialCentre L _ A.quasiSemisimple).1
  have hI (t : Geom L.group) : t ∈ L.I r ↔ y * t * y⁻¹ ∈ L.I q := by
    rw [← hy, I_conj]
  let x := y⁻¹ * a * y
  let u := y⁻¹ * (σ • y)
  have hx (t) (ht : t ∈ L.I r) : x * t = t * x := by
    have he : y * t * y⁻¹ * a = a * (y * t * y⁻¹) := ha.2 _ (hq ((hI t).mp ht))
    unfold x
    calc
      _ = y⁻¹ * (a * (y * t * y⁻¹)) * y := by group
      _ = _ := by rw [← he]; group
  have hb' (t) (ht : t ∈ L.I r) : b * t = t * b :=
    (show t * b = b * t from hb.2 _ (hi.1 ht)).symm
  have hxt := Y.mem_range_of_centralizes_I hr hx
  have hbt := Y.mem_range_of_centralizes_I hr hb'
  have hxu : x * u = u * x := by
    obtain ⟨v,hv⟩ := hxt
    obtain ⟨s,hs'⟩ : u ∈ Y.incl.range := hu
    rw [← hv, ← hs', ← map_mul, mul_comm, map_mul]
  let w := y⁻¹ * a * (σ • y) * b⁻¹
  have hw : w = u * (x * b⁻¹) := by
    rw [← mul_assoc, ← hxu]
    unfold x u w
    group
  have hfix : (geomChart L.twist).conj w r = r := by
    have he := translate hea y
    rw [hy, heb, mul_right_inj] at he
    unfold w
    rw [TwistedSpace.conj_mul, ← he, ← TwistedSpace.conj_mul, mul_inv_cancel]
    change (1 : Geom L.group)⁻¹ * r * geomAut L.twist 1 = r
    rw [map_one, inv_one, one_mul, mul_one]
  have hwI : w ∈ L.I r := Y.toral_stabilizer_mem_I hr (by
    rw [hw]
    exact Y.incl.range.mul_mem hu (Y.incl.range.mul_mem hxt (Y.incl.range.inv_mem hbt))) hfix
  refine ⟨y * w * y⁻¹, (hI _).mp hwI, fun z hz => ?_⟩
  have ht : y⁻¹ * z * y ∈ L.I r := (hI _).mpr (by
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    exact hz)
  rw [show (σ • y) * y⁻¹ = y * u * y⁻¹ by unfold u; group]
  apply inner_of_factor y w u (x * b⁻¹) z hw
  exact ((show Commute x _ from hx _ ht).mul_left
    (show Commute b _ from hb' _ ht).inv_left).eq

/-- In particular, transport always identifies the points if the twist
fixes the toral discrepancies, as in the untwisted case. -/
theorem identifies_of_fixed (X : SpecialData D) (Y : EndoscopicTorus L) (y : Geom L.group)
    (hr : (geomChart L.twist).conj y X.point ∈ Y.incl.range)
    (hu : ∀ σ : Gal F, y⁻¹ * (σ • y) ∈ Y.incl.range)
    (hf : ∀ σ : Gal F, geomAut L.twist (y⁻¹ * (σ • y)) = y⁻¹ * (σ • y)) :
    D.Identifies X.point ((geomChart L.twist).conj y X.point) y := by
  apply specialToralTransport X Y _ y rfl hr
  intro σ
  refine ⟨(σ • y) * y⁻¹, ?_, fun _ _ => rfl⟩
  have h := Y.toral_stabilizer_mem_I hr (hu σ) (by
    let r := (geomChart L.twist).conj y X.point
    let u := y⁻¹ * (σ • y)
    change u⁻¹ * r * geomAut L.twist u = r
    have hc : r * u = u * r := by
      obtain ⟨a,ha⟩ : r ∈ Y.incl.range := hr
      obtain ⟨b,hb⟩ : u ∈ Y.incl.range := hu σ
      rw [← ha, ← hb, ← map_mul, mul_comm, map_mul]
    rw [mul_assoc, show geomAut L.twist u = u from hf σ, hc, inv_mul_cancel_left])
  rw [I_conj, mul_inv_cancel_left] at h
  exact h

end ToralCentralDescent

theorem toralCentralDescent : ToralCentralDescentStatement.{u} := by
  intro F _ _ L G θ D X Y y r hr hu
  constructor
  · intro h
    obtain ⟨A,B,_,hB,_,hs,_⟩ := h.2
    exact ToralCentralDescent.of_special (D := D) ⟨B,hB,hs⟩
  · intro h
    apply specialToralTransport X Y r y rfl hr
    exact fun σ => ToralCentralDescent.inner X.special Y rfl hr σ (hu σ) (h σ)

end Langlands.Stabilization.TwistedElliptic
