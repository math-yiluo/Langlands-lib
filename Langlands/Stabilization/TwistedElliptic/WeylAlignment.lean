import Langlands.Stabilization.TwistedElliptic.WeylRestriction
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Rational.TorusTransporterOrbit

/-! # Aligning regular cocharacters by conjugation in a reductive subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme Dynamic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {H G : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Transport a represented dynamic centralizer by an automorphism. -/
theorem move_centralizer (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {t : T.toGrp ⟶ G} (ht : IsMaximalTorus t)
    (hz : centralizer z = SubgroupFunctor.range t) (e : G ≅ G) :
    centralizer (z ≫ e.hom) = SubgroupFunctor.range (t ≫ e.hom) := by
  have h : (centralizer z).IsRepresentedBy t := ⟨ht.2.1.mono_overHom,hz.symm⟩
  rw [centralizer_eq_comap_of_iso (z ≫ e.hom) e.symm, Iso.symm_hom, comp_hom_comp_inv]
  exact (h.comp_iso e).2.symm

/-- The centralizer of the whole restricted torus in the ambient group recovers
 the original ambient torus. -/
theorem recover {j : H ⟶ G}
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) {s : S.toGrp ⟶ H}
    (hs : IsMaximalTorus s) (hsz : centralizer z = SubgroupFunctor.range s)
    {t : T.toGrp ⟶ G} (ht : IsMaximalTorus t)
    (hz : centralizer (z ≫ j) = SubgroupFunctor.range t) :
    centralizer (z ≫ j) = torusCentralizer (s ≫ j) := by
  have hrep : (centralizer z).IsRepresentedBy s := ⟨hs.2.1.mono_overHom, hsz.symm⟩
  have hrep' : (centralizer (z ≫ j)).IsRepresentedBy t := ⟨ht.2.1.mono_overHom,hz.symm⟩
  have hle : SubgroupFunctor.range (s ≫ j) ≤ centralizer (z ≫ j) := by
    intro U x hx
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    have hu : u ≫ s.hom.hom ∈ (centralizer z).carrier U := by
      rw [hsz]
      exact SubgroupFunctor.mem_range.mpr ⟨_,rfl⟩
    exact centralizer_le_comap z j U hu
  refine le_antisymm ?_ ?_
  · rw [hz]
    exact range_le_torusCentralizer_of_factor _ _ (hrep'.liftOfLE _ hle)
      (hrep'.liftOfLE_comp _ hle)
  · have h := torusCentralizer_le_dynamicCentralizer (s ≫ j)
      (hrep.liftOfLE _ (range_le_centralizer z))
    rwa [← Category.assoc, hrep.liftOfLE_comp] at h

variable [IsAlgClosed k] {T' : CommGroupScheme (Spec (CommRingCat.of k))}

set_option maxHeartbeats 1000000 in
/-- Conjugate inside the subgroup to match both the restricted parabolic and
 the ambient centralizer of a second regular cocharacter. -/
theorem align (hH : IsConnectedReductive H) {j : H ⟶ G} (hj : IsClosedSubgroup j)
    (v z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    {t : T.toGrp ⟶ G} {t' : T'.toGrp ⟶ G} (ht : IsMaximalTorus t) (ht' : IsMaximalTorus t')
    (hv : centralizer (v ≫ j) = SubgroupFunctor.range t)
    (hz : centralizer (z ≫ j) = SubgroupFunctor.range t') :
    ∃ y : rationalPoints H, parabolic (v ≫ (H.innerIso y).hom) = parabolic z ∧
      centralizer ((v ≫ (H.innerIso y).hom) ≫ j) = centralizer (z ≫ j) := by
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  obtain ⟨S, s, hs, he⟩ := preimage hH hj v t hv
  obtain ⟨S', s', hs', he'⟩ := preimage hH hj z t' hz
  have hvs : centralizer v = SubgroupFunctor.range s := by
    rw [he, centralizer_eq_comap_of_isClosedSubgroup v j hj, hv]
  have hzs : centralizer z = SubgroupFunctor.range s' := by
    rw [he', centralizer_eq_comap_of_isClosedSubgroup z j hj, hz]
  obtain ⟨y, φ, ψ, hb, ha⟩ := borelPairConjugacy k H _ _ _ _ _ _ _ _
    (pair hH hs v hvs) (pair hH hs' z hzs)
  let e := H.innerIso y
  refine ⟨y, ?_, ?_⟩
  · rw [parabolic_eq_comap_of_iso (v ≫ e.hom) e.symm, Iso.symm_hom, comp_hom_comp_inv,
      ← ((Affine.isRepresentedBy_parabolicHom v).comp_iso e).2, hb,
      SubgroupFunctor.range_iso_comp, (Affine.isRepresentedBy_parabolicHom z).2]
  · have heq : centralizer (v ≫ e.hom) = SubgroupFunctor.range s' := by
      rw [move_centralizer _ hs hvs, ha]
      exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso ψ) s'
    let f := G.innerIso (y ≫ j.hom.hom)
    have hmove : centralizer ((v ≫ e.hom) ≫ j) = SubgroupFunctor.range (t ≫ f.hom) := by
      rw [Category.assoc, innerIso_hom_comp, ← Category.assoc]
      exact move_centralizer _ ht hv f
    exact (recover _ hs' heq (ht.comp_iso f) hmove).trans (recover _ hs' hzs ht' hz).symm

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
