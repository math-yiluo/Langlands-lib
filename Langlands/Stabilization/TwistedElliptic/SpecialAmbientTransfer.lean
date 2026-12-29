import Langlands.Stabilization.TwistedElliptic.SpecialAmbientShift
import Langlands.Stabilization.TwistedElliptic.ToralCorrectionProof

/-! # Transfer of ambient cocycles to relative classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Global Adelic Centralizer InnerAbCore

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q q' : Geom L.group}
  {M : StableModel L q} {N : StableModel L q'} {R : TorusResolution M.i}
  {S : TorusResolution N.i} {e : Geom L.group → Geom L.group}
  {A : R.Alignment S e} {B : A.Correction} {φ : R.tori.classes.Transport S.tori.classes}

namespace Alignment

/-- A comparison induced by inner conjugation admits a conjugating point on the
simply connected cover, since changing it by a central factor has no effect. -/
theorem exists_conjugator (H : S.InnerLaws D) {y : Geom L.group}
    (A : R.Alignment S (fun x => y⁻¹ * x * y)) :
    ∃ p : Geom S.CG, ∀ x, onPoints S.t (geomIso A.t x) =
      onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹ := by
  obtain ⟨p, hp⟩ := H.lift_central (onPoints N.i A.k * y⁻¹)
  refine ⟨p, fun x => ?_⟩
  have h := (InnerFormTransport.commute_of_isCentralPoint hp
    (onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹)).eq
  rw [A.ambient]
  apply mul_right_cancel (b := onPoints N.i A.k * y⁻¹ * (onPoints (S.πG ≫ S.dG) p)⁻¹)
  rw [← h]
  group

/-- On the projection of an ambient cocycle the stable toral part is trivial.
The two summands of `delta` provide the remaining correction terms. -/
theorem Induces.ambient_cycle (h : A.Induces B φ)
    {w : Gal F → WidePoints R.Tsc.toGrp} {t : WidePoints R.T.toGrp}
    {w' : Gal F → WidePoints S.Tsc.toGrp} (hw : (1, w, t) ∈ R.ambient.cycles)
    (hw' : (1, w', atWide A.t.hom t) ∈ S.ambient.cycles)
    (he : ∀ σ, w' σ = atWide A.b.hom (w σ) * atWide (B.delta σ) (action R.T.toGrp σ t)) :
    φ.onH0 (R.ambientToClasses (R.ambient.classOf ⟨(1, w, t), hw⟩)) =
      S.ambientToClasses (S.ambient.classOf ⟨(1, w', atWide A.t.hom t), hw'⟩) := by
  obtain ⟨K, hK⟩ := toralCorrection A B φ h
  let x := R.tori.projection.cycles (R.fromAmbient.cycles ⟨(1, w, t), hw⟩)
  let x' := S.tori.projection.cycles (S.fromAmbient.cycles ⟨(1, w', atWide A.t.hom t), hw'⟩)
  suffices hm : K.Matches 1 (proj R.T t) x.val x'.val from hm.onH0 x.property x'.property
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro σ
    have hσ : action R.T.toGrp σ t = wideMap R.r (w σ) * t := hw.2.2.2.2 σ
    change 1 * proj R.T (action R.T.toGrp σ t) = proj R.T (wideMap R.r (w σ)) * proj R.T t
    rw [one_mul, hσ, map_mul]
  · intro σ τ
    change proj S.Ssc 1 = φ.a (proj R.Ssc 1) * K.Z σ 1
    rw [map_one, map_one, map_one, map_one, one_mul]
  · intro σ
    change proj S.Tsc (w' σ) = φ.b (proj R.Tsc (w σ)) * S.tori.classes.f (K.Z σ (proj R.T t)) *
      φ.V σ (proj R.V (wideMap R.v t))
    rw [he, B.delta_wide, map_mul, map_mul, h.2.1, hK, h.2.2.2.2.1, mul_assoc]
    rfl
  · change proj S.V (wideMap S.v (atWide A.t.hom t)) = φ.c (proj R.V (wideMap R.v t))
    rw [h.2.2.1, A.quotient_wide]

/-- Transport the lift used to define inner abelianization. Uniqueness on the
target identifies the shifted lift with the prescribed target class. -/
theorem Induces.inner_ab (h : A.Induces B φ) (H : S.InnerLaws D) {p : Geom S.CG}
    (hp : ∀ x, onPoints S.t (geomIso A.t x) =
      onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹)
    {g : AdelicGroupPoints F G} {z : R.AmbientH0} {z' : S.AmbientH0}
    (hz : R.HasInnerAb D g z) (hz' : S.HasInnerAb D g z') :
    φ.onH0 (R.ambientToClasses z) = S.ambientToClasses z' := by
  obtain ⟨X, t, w, U, he, hu, hcen, hy, hw, rfl⟩ := hz
  obtain ⟨c, hc⟩ := exists_cover_map R S
  obtain ⟨Q, hQ⟩ := H.exists_conj (wideMap R.t t) (diagonal S.CG p)
  have hu' : S.IsInnerLift D (fun σ => onPoints c (U σ)) := by
    refine ⟨hu.comp _, fun σ => ?_⟩
    rw [← StableIndexCount.onPoints_comp, hc]
    exact hcen σ
  have he' := he.trans (shift_factor hp hc hQ H X)
  obtain ⟨w', hw', hy'⟩ := exists_cycle_of_lift H hu' he'
  have hz₁ : S.HasInnerAb D g (S.ambient.classOf ⟨(1, w', atWide A.t.hom t), hw'⟩) :=
    ⟨_, _, _, _, he', hu'.1, hu'.2, hy', hw', rfl⟩
  rw [← hasInnerAb_unique H hz₁ hz']
  apply h.ambient_cycle hw hw'
  intro σ
  obtain ⟨Y, hY, hXY⟩ := hy σ
  obtain ⟨Y', hY', hXY'⟩ := hy' σ
  obtain ⟨Y'', hY'', hXY''⟩ := shift_lift B hp hc hQ H σ (w σ) (hw.2.2.2.2 σ) X (U σ) Y hY hXY
  rw [H.unique_conj _ _ _ _ hY' hY''] at hXY'
  let : Mono S.tsc.hom.hom := S.maxTsc.2.1.mono_overHom
  exact wideMap_injective S.tsc (mul_left_cancel (hXY'.symm.trans hXY''))

end Alignment
end Langlands.Stabilization.TwistedElliptic.TorusResolution
