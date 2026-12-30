import Langlands.Stabilization.TwistedElliptic.FixedWeylCorrection
import Langlands.Stabilization.TwistedElliptic.WeylDiscrepancy
import Langlands.Stabilization.TwistedElliptic.GeometricTorusTransferProof
import Langlands.Stabilization.TwistedElliptic.MarkedConjugation
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Rationalizing the transported torus inside a fixed subgroup -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution EndoscopicTorus
open WeylPoints StableIndexCount

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace FixedCorrection

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

private theorem descend (a : T.toGrp ⟶ L.group) (ha : IsClosedSubgroup a)
    (hT : IsTorus (geometric T).toGrp) (y : Geom L.group)
    (h : ∀ (σ : Gal F) (z : Geom T.toGrp), ∃ b : Geom T.toGrp,
      σ • (y * onPoints a z * y⁻¹) = y * onPoints a b * y⁻¹) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ L.group)
      (e : overClosure U.toGrp ≅ overClosure T.toGrp),
      IsTorus U.toGrp ∧ (bc).map i = e.hom ≫ (bc).map a ≫ (MarkedIndex.inner y).hom := by
  let m := (bc).map a ≫ (MarkedIndex.inner y).hom
  have hm : IsClosedSubgroup m := (ha.baseChange (toAlgebraicClosure F)).comp_iso _
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : Smooth ((bc).obj T.toGrp).X.hom := hT.smooth
  have : IsReduced ((bc).obj T.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((bc).obj T.toGrp).X.hom
  have hr (p : rationalPoints (overClosure L.group)) :
      p ∈ (SubgroupFunctor.range m).carrier (Over.mk (𝟙 _)) ↔
        ∃ z, geomEquiv L.group p = y * onPoints a z * y⁻¹ := by
    have he (z : rationalPoints (overClosure T.toGrp)) :
        geomEquiv L.group (z ≫ m.hom.hom) = y * onPoints a (geomEquiv T.toGrp z) * y⁻¹ := by
      change geomEquiv L.group (rationalPoints.map m z) = _
      have e := atGeom_comp' ((bc).map a) (MarkedIndex.inner y).hom (geomEquiv T.toGrp z)
      rw [MarkedIndex.inner_apply, ← onPoints_eq_atGeom] at e
      unfold atGeom at e
      rw [MulEquiv.symm_apply_apply] at e
      exact e
    rw [SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,he z⟩
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := (geomEquiv T.toGrp).surjective z
      exact ⟨w,(geomEquiv L.group).injective ((he w).trans hz.symm)⟩
  have hgal (σ : Gal F) (p : rationalPoints (overClosure L.group))
      (hp : p ∈ (SubgroupFunctor.range m).carrier (Over.mk (𝟙 _))) :
      GaloisPointComparison.rationalConjugate F K L.group σ p ∈
        (SubgroupFunctor.range m).carrier (Over.mk (𝟙 _)) := by
    obtain ⟨z,hz⟩ := (hr p).mp hp
    apply (hr _).mpr
    have he : geomEquiv L.group (GaloisPointComparison.rationalConjugate F K L.group σ p) =
        σ • geomEquiv L.group p :=
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K L.group σ p
    rw [he,hz]
    exact h σ z
  have hd := Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hm
    (Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hm hgal)
  obtain ⟨U,i,e,hU,_,he⟩ := IsTorus.exists_descent_of_overlap_range_eq
    (k := F) («K» := K) (T := geometric T) (G := L.group) (i := m) hT hm hd
  exact ⟨U,i,e,hU,he⟩

set_option maxHeartbeats 2200000 in
private theorem rationalize (j : H ⟶ L.group) (hH : IsQuasiSplit H) (hj : IsClosedSubgroup j)
    (t : T.toGrp ⟶ H) (ht : IsMaximalTorus t) (y : Geom L.group) (v : Gal F → Geom H)
    (hn : ∀ (σ : Gal F) (a : Geom T.toGrp), v σ * onPoints t a * (v σ)⁻¹ ∈ (onPoints t).range)
    (hv : ∀ (σ : Gal F) (a : Geom T.toGrp),
      σ • (y * onPoints (t ≫ j) a * y⁻¹) =
        y * onPoints j (v σ * onPoints t (σ • a) * (v σ)⁻¹) * y⁻¹) :
    ∃ x : Geom H, ∀ σ : Gal F, v σ * (σ • x)⁻¹ * x ∈ (onPoints t).range := by
  have : Smooth H.X.hom := hH.isConnectedReductive.smooth
  have : IsAffineHom H.X.hom := hH.isConnectedReductive.isAffineHom
  have htK : IsMaximalTorus (T := geometric T) ((bc).map t) :=
    (maximalTorusBaseChange F K H T t ht.1 ht.2.1).mp ht
  have hm (σ : Gal F) (a : Geom T.toGrp) : ∃ b : Geom T.toGrp,
      σ • (y * onPoints (t ≫ j) a * y⁻¹) = y * onPoints (t ≫ j) b * y⁻¹ := by
    obtain ⟨b,hb⟩ := hn σ (σ • a)
    exact ⟨b, by rw [hv, onPoints_comp, hb]⟩
  obtain ⟨U,i,e,hU,he⟩ := descend (L := L) (T := T) (t ≫ j) (ht.2.1.comp hj) htK.1 y hm
  let f : overClosure U.toGrp ⟶ overClosure H := e.hom ≫ (bc).map t
  have hf : IsMaximalTorus (T := geometric U) f :=
    IsMaximalTorus.iso_comp (T' := geometric U) (T := geometric T) (i := (bc).map t) e htK
  have hi (a : Geom U.toGrp) : onPoints i a = y * onPoints j (atGeom f a) * y⁻¹ := by
    have hi' : (bc).map i = (f ≫ (bc).map j) ≫ (MarkedIndex.inner y).hom := by
      rw [he, Functor.map_comp]
      simp only [f, Category.assoc]
    rw [onPoints_eq_atGeom i, hi', atGeom_comp' (f ≫ (bc).map j) (MarkedIndex.inner y).hom,
      MarkedIndex.inner_apply, atGeom_comp' f ((bc).map j), ← onPoints_eq_atGeom j]
  have hf' (a : Geom U.toGrp) : atGeom f a = onPoints t (atGeom e.hom a) := by
    exact (atGeom_comp' e.hom ((bc).map t) a).trans (onPoints_eq_atGeom t _).symm
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have hgal (σ : Gal F) (a : Geom U.toGrp) :
      atGeom f (σ • a) = v σ * (σ • atGeom f a) * (v σ)⁻¹ := by
    have h := onPoints_smul i σ a
    rw [hi (σ • a), hi a, hf' a, ← onPoints_comp t j, hv, onPoints_smul t, ← hf' a] at h
    exact onPoints_injective j (mul_left_cancel (mul_right_cancel h))
  obtain ⟨x,hx⟩ := geometricTorusTransfer (H := H) (T := U) hH hU f hf v hgal
  refine ⟨x, fun σ => ?_⟩
  obtain ⟨s,hs⟩ := hx σ
  exact ⟨atGeom e.hom s, ((hf' s).symm.trans hs.symm)⟩

private theorem compare_actions {S : EndoscopicTorus L} (hS : S.Geometric)
    {n u : Geom L.group} {r : MulAut S.Target} (hn : S.Carries S n r) (hu : S.Carries S u r)
    {z : Geom L.group} (hz : z ∈ S.incl.range) : n * z * n⁻¹ = u * z * u⁻¹ := by
  have h := hn.trans hu.symm
  rw [MulEquiv.self_trans_symm] at h
  obtain ⟨a,ha⟩ := (carries_refl_iff hS (endoscopicRoots S).1 _).mp h
  have hc : u⁻¹ * n * z = z * (u⁻¹ * n) := by
    obtain ⟨b,rfl⟩ := hz
    rw [← ha, ← map_mul, ← map_mul, mul_comm a b]
  calc
    _ = u * (u⁻¹ * n * z) * n⁻¹ := by group
    _ = _ := by rw [hc]; group

end FixedCorrection

open FixedCorrection

theorem fixedWeylCorrection : FixedWeylCorrectionStatement.{u} := by
  intro hw F _ _ L S hS y hy
  obtain ⟨H,j,hH,hj,hfix,T,t,ht,hr,hlift⟩ := hw S hS
  let n (σ : Gal F) := y⁻¹ * (σ • y)
  have hn (σ : Gal F) : ∃ r : MulAut S.Target, S.Carries S (n σ) r :=
    carries_of_normalizer_class hS (hy σ).1 (hy σ).2
  choose r hnr using hn
  choose v hv using fun σ => hlift (r σ) ⟨n σ,hnr σ⟩
  have hmem (z : Geom T.toGrp) : onPoints j (onPoints t z) ∈ S.incl.range :=
    (hr _).mpr ⟨z,rfl⟩
  have hn' (σ : Gal F) (a : Geom T.toGrp) :
      v σ * onPoints t a * (v σ)⁻¹ ∈ (onPoints t).range := by
    apply (hr _).mp
    rw [map_mul, map_mul, map_inv]
    exact ((hv σ).normalizes _).mp (hmem a)
  have hv' (σ : Gal F) (a : Geom T.toGrp) :
      σ • (y * onPoints (t ≫ j) a * y⁻¹) =
        y * onPoints j (v σ * onPoints t (σ • a) * (v σ)⁻¹) * y⁻¹ := by
    rw [smul_mul', smul_mul', smul_inv', ← onPoints_smul, onPoints_comp t j,
      map_mul, map_mul, map_inv, ← compare_actions hS (hnr σ) (hv σ) (hmem (σ • a))]
    unfold n
    group
  obtain ⟨x,hx⟩ := rationalize (L := L) (T := T) j hH hj t ht y v hn' hv'
  refine ⟨onPoints j x, ?_, fun σ => ?_⟩
  · change atGeom ((GroupScheme.baseChange (toAlgebraicClosure F)).map L.twist.hom)
      (onPoints j x) = _
    rw [← onPoints_eq_atGeom, ← onPoints_comp, hfix]
  · have h := (hv σ).symm.trans (hnr σ)
    rw [MulEquiv.symm_trans_self] at h
    have h₁ := (carries_refl_iff hS (endoscopicRoots S).1 _).mp h
    have h₂ := (hr _).mpr (hx σ)
    rw [map_mul, map_mul, map_inv, onPoints_smul] at h₂
    have h₃ := S.incl.range.mul_mem h₁ h₂
    rw [mul_assoc (n σ), mul_assoc (onPoints j (v σ)), inv_mul_cancel_left,
      ← mul_assoc] at h₃
    exact h₃

end Langlands.Stabilization.TwistedElliptic
