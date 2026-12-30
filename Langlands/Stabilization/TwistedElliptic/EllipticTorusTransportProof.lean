import Langlands.Stabilization.TwistedElliptic.EllipticTorusTransport
import Langlands.Stabilization.TwistedElliptic.AdmissibleTorusTransportProof
import Langlands.Stabilization.TwistedElliptic.FixedWeylProof
import Langlands.Stabilization.TwistedElliptic.AnisotropicResolutionProof
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.Stabilization.TwistedElliptic.PreservedAmbientTorusProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusEllipticityProof
import Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof

/-! # An elliptic torus for the geometric twisted class -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 AdmissibleTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace StableModel

variable {F : Type u} [Field F]

local notation "𝔾ₘ" => Gm (Spec (CommRingCat.of F))

variable [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)

private theorem central_of_component (χ : (𝔾ₘ).toGrp ⟶ identityComponent M.I)
    (hχ : IsCentral χ) : IsCentral (χ ≫ identityComponentι M.I) := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  let ψ := χ ≫ identityComponentι M.I ≫ M.i
  have hr := Dynamic.Affine.isRepresentedBy_centralizerHom ψ
  have hle : SubgroupFunctor.range M.i ≤ Dynamic.centralizer ψ := by
    rw [← hr.2]
    apply (stableModelGeneration M).2 _ _ (Dynamic.Affine.isClosedSubgroup_centralizerHom ψ)
    · rw [hr.2, SubgroupFunctor.range_le_iff_comap_eq_top]
      have : Mono (identityComponentι M.I ≫ M.i).hom.hom :=
        ((IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed).mono_overHom
      exact (Dynamic.centralizer_eq_comap_of_mono χ (identityComponentι M.I ≫ M.i)).symm.trans
        ((isCentral_iff_dynamicCentralizer_eq_top χ).mp hχ)
    · rw [hr.2, ← torusCentralizer_gm_eq_dynamicCentralizer, torusCentralizer_eq_centralizer_range]
      exact fun U _ hx => SubgroupFunctor.center_le_centralizer _ U hx.1
  have := M.closed.mono_overHom
  rw [isCentral_iff_dynamicCentralizer_eq_top,
    Dynamic.centralizer_eq_comap_of_mono (χ ≫ identityComponentι M.I) M.i, Category.assoc]
  exact SubgroupFunctor.range_le_iff_comap_eq_top.mp hle


/-- In an elliptic stable model, every rational cocharacter in the toral
centralizer of an anisotropic maximal torus on the derived cover is central
in the ambient group. -/
theorem central_of_commuting_anisotropic (hM : M.Elliptic)
    {D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ identityComponent M.I} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ C}
    (hs : IsMaximalTorus s) (han : IsAnisotropic S.toGrp)
    (χ : (𝔾ₘ).toGrp ⟶ L.group)
    (hχ : SubgroupFunctor.range χ ≤ toralCentralizer M.i (s ≫ π ≫ d ≫ identityComponentι M.I)) :
    IsCentral χ := by
  unfold toralCentralizer at hχ
  have hi : SubgroupFunctor.range χ ≤ SubgroupFunctor.range M.i := fun U _ hx => (hχ U hx).1
  have hz : SubgroupFunctor.range χ ≤
      (SubgroupFunctor.range ((s ≫ π ≫ d ≫ identityComponentι M.I) ≫ M.i)).centralizer :=
    fun U _ hx => (hχ U hx).2
  have hr : (SubgroupFunctor.range M.i).IsRepresentedBy M.i := ⟨M.closed.mono_overHom, rfl⟩
  obtain ⟨χI, rfl⟩ := hr.exists_comp_eq χ hi
  obtain ⟨χ₀, rfl, _⟩ :=
    IdentityComponent.existsUnique_factor_of_isSplitTorus M.I isSplitTorus_gm χI
  have hcentral : IsCentral χ₀ := by
    apply TorusResolution.central_of_commuting_cover_torus h hs han
    have : Mono (identityComponentι M.I ≫ M.i).hom.hom :=
      ((IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed).mono_overHom
    rw [← torusCentralizer_comp_comap_of_mono _ (identityComponentι M.I ≫ M.i),
      SubgroupFunctor.range_le_iff_comap_eq_top, ← SubgroupFunctor.comap_comp,
      ← SubgroupFunctor.range_le_iff_comap_eq_top, torusCentralizer_eq_centralizer_range]
    simpa only [Category.assoc] using hz
  obtain ⟨A, a, ha, hat⟩ := hM
  obtain ⟨f, hf⟩ := ha.exists_factor isSplitTorus_gm (M.central_of_component χ₀ hcentral)
  rw [← hf, Category.assoc]
  apply IsCentral.comp
  intro U x
  exact (hat.2.1 U (show x ≫ (a ≫ M.i).hom.hom ∈ (SubgroupFunctor.range (a ≫ M.i)).carrier U
    from ⟨x, rfl⟩)).1

end StableModel

theorem ellipticTorusTransport : EllipticTorusTransportStatement.{u} := by
  intro F _ _ L G θ D X hX
  have hq : L.SemiSpecial X.point := by
    obtain ⟨A,hA,hsp⟩ := X.special
    rw [← hA]
    exact hsp.1
  obtain ⟨S,s,hs,han⟩ := numberFieldAnisotropicMaximalTorus F _
    X.R.coverI.isSimplyConnectedCover.isSimplyConnected
  have hco := X.model.central_of_commuting_anisotropic hX X.R.coverI hs han
  let a := s ≫ X.R.πI ≫ X.R.dI
  obtain ⟨T,t,_,⟨f,hf⟩,P,hP⟩ := preservedAmbientTorus X.model hq.1 S a hs.1
  have hp := pair_range P t hP
  have hg (σ : Gal F) (z : Geom L.group) :
      σ • z ∈ L.pairTorus X.point P ↔ z ∈ L.pairTorus X.point P := by
    rw [hp]
    exact smul_range t σ z
  obtain ⟨Y,d,hr,hd,he⟩ := admissibleTorusTransport fixedWeyl P hq hg
  have hJ (σ : Gal F) : (σ • d) * d⁻¹ ∈ L.J X.point := by
    have h := (he _).mpr (hd σ)
    rw [mul_inv_cancel_left] at h
    exact (show L.pairTorus X.point P ≤ L.J X.point from
      le_sup_of_le_right (le_iSup (L.pairTorus X.point) P)) h
  refine ⟨Y,d,?_,hr,hd,hJ,?_⟩
  · apply endoscopicTorusEllipticity X.model
      (s ≫ X.R.πI ≫ X.R.dI ≫ identityComponentι X.model.I) hs.1 hco Y d hr hd
    intro z
    rw [← he, hp, ← mul_assoc d, mul_inv_cancel_left, mul_inv_cancel_right]
    refine ⟨onPoints f z, ?_⟩
    rw [← StableIndexCount.onPoints_comp, hf]
    simp only [a, Category.assoc]
  · intro hc
    apply specialToralTransport X Y _ d rfl hr
    intro σ
    refine ⟨1,(L.I X.point).one_mem,fun z hz => ?_⟩
    have hi := specialCentre L X.point hq.1
    have hz' := hi.2.2.1 z (hi.1 hz) (hc z hz)
    have heq : ((σ • d) * d⁻¹) * z = z * ((σ • d) * d⁻¹) := hz'.2 _ (hJ σ)
    rw [heq, mul_inv_cancel_right, one_mul, inv_one, mul_one]

end Langlands.Stabilization.TwistedElliptic
