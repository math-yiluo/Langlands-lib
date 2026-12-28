import Langlands.Stabilization.TwistedElliptic.PreTorusProof

/-! # Common anisotropic torus for a lattice of pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.FixedTate

open GroupScheme GeometricRoot Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [PerfectField F]
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}

omit [PerfectField F] in
theorem vanish_projection {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hU : IsTorus U.toGrp) (ha : IsAnisotropic U.toGrp) (f : S.toGrp ⟶ U.toGrp)
    (ν : cocharacterLattice S) :
    cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) S ν ≫
      geomTorusMap f = 0 := by
  have : IsAffine U.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hU
  have : IsAffineHom U.toGrp.X.hom := isAffineHom_of_isAffine _
  have hν : ν ≫ Additive.ofMul f = 0 := by
    have h0 := ha.cocharacter_eq_zero (CommGroupScheme.groupHom ν ≫ f)
    apply CommGroupScheme.hom_ext_points
    intro W x
    rw [comp_groupHom_zero]
    change x ≫ (CommGroupScheme.groupHom ν ≫ f).hom.hom = 1
    rw [h0]
    exact MonObj.comp_one x
  have hc : cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) S ν ≫
      geomTorusMap f = cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) U
        (ν ≫ Additive.ofMul f) := by
    change (_ ≫ _) ≫ _ = _ ≫ _
    rw [Category.assoc, Functor.map_comp]
  rw [hc, hν, map_zero]

/-- A Galois-stable sublattice of the product of the two cocharacter lattices gives
an anisotropic torus with both projections defined over the ground field. -/
theorem realize_pairs (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)
    (ha : IsAnisotropic U.toGrp) (hb : IsAnisotropic V.toGrp)
    (Y : Submodule ℤ (X U × X V))
    (hY : ∀ σ : Gal F, ∀ x ∈ Y, (latticeAction U σ x.1, latticeAction V σ x.2) ∈ Y) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (p : S.toGrp ⟶ U.toGrp)
      (q : S.toGrp ⟶ V.toGrp), IsTorus S.toGrp ∧ IsAnisotropic S.toGrp ∧
      ∀ x y, (x,y) ∈ Y ↔ ∃ z : X S, z ≫ geomTorusMap p = x ∧ z ≫ geomTorusMap q = y := by
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) U hU
  have ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) V hV
  obtain ⟨hu,hu'⟩ := hs.free_finite_cocharacterLattice
  obtain ⟨hv,hv'⟩ := ht.free_finite_cocharacterLattice
  have : IsNoetherian ℤ (X U × X V) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : Module.Free ℤ Y := Module.Free.of_basis (Y.basisOfPid (Module.Free.chooseBasis ℤ _)).2
  have : Module.Finite ℤ Y := Module.Finite.of_injective Y.subtype Subtype.val_injective
  let ρ := ((latticeAction U).prod (latticeAction V)).subrepresentation Y
    (fun σ x hx => Submodule.mem_comap.mpr (hY σ x hx))
  have hρ : IsOpen (ρ.asGroupHom.ker : Set (Gal F)) := by
    obtain ⟨K,hK,hfix⟩ := torusLatticeGaloisContinuity F (AlgebraicClosure F) U hs
    obtain ⟨K',hK',hfix'⟩ := torusLatticeGaloisContinuity F (AlgebraicClosure F) V ht
    refine Subgroup.isOpen_mono (H₁ := K.fixingSubgroup ⊓ K'.fixingSubgroup) (fun σ hσ => ?_)
      (K.fixingSubgroup_isOpen.inter K'.fixingSubgroup_isOpen)
    have h1 := (hfix σ ((IntermediateField.mem_fixingSubgroup_iff K σ).mp hσ.1)).2
    have h2 := (hfix' σ ((IntermediateField.mem_fixingSubgroup_iff K' σ).mp hσ.2)).2
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [Representation.asGroupHom_apply]
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    change (latticeAction U σ m.val.1, latticeAction V σ m.val.2) = m.val
    rw [h1,h2]
    rfl
  let l := (LinearMap.fst ℤ (X U) (X V)).comp Y.subtype
  let r := (LinearMap.snd ℤ (X U) (X V)).comp Y.subtype
  obtain ⟨S,p,e,hS,he,hp⟩ := torusGaloisCocharacterRealization F (AlgebraicClosure F) Y
    ρ hρ U hU l.toAddMonoidHom (fun _ _ => rfl)
  let g := r.comp e.symm.toIntLinearEquiv.toLinearMap
  have hg (m : Y) : g (e m) = m.val.2 := congrArg r (e.symm_apply_apply m)
  have hσ (σ : Gal F) (x : X S) : g (latticeAction S σ x) = latticeAction V σ (g x) := by
    obtain ⟨m,rfl⟩ := e.surjective x
    rw [← he, hg, hg]
    rfl
  obtain ⟨q,hq⟩ := Endoscopy.Rigid.exists_hom_of_latticeMap (K := AlgebraicClosure F) hS hV g hσ
  have h1 (m : Y) : e m ≫ geomTorusMap (CommGroupScheme.groupHom p) = m.val.1 := hp m
  have h2 (m : Y) : e m ≫ geomTorusMap (CommGroupScheme.groupHom q) = m.val.2 :=
    (LinearMap.congr_fun hq (e m)).trans (hg m)
  refine ⟨S,CommGroupScheme.groupHom p,CommGroupScheme.groupHom q,hS,?_,?_⟩
  · apply isAnisotropic_of_cocharacter_eq_zero
    intro ν
    apply cocharacterLattice.algebraBaseChange_injective F (AlgebraicClosure F) S
    rw [map_zero]
    obtain ⟨m,hm⟩ := e.surjective (cocharacterLattice.baseChange
      (algebraBaseMap F (AlgebraicClosure F)) S ν)
    have hm0 : m = 0 := by
      apply Subtype.ext
      refine Prod.ext ((h1 m).symm.trans ?_) ((h2 m).symm.trans ?_)
      · rw [hm]; exact vanish_projection hU ha _ ν
      · rw [hm]; exact vanish_projection hV hb _ ν
    exact hm.symm.trans ((congrArg e hm0).trans e.map_zero)
  · intro x y
    constructor
    · intro hxy
      exact ⟨e ⟨(x,y),hxy⟩, h1 _, h2 _⟩
    · rintro ⟨z,rfl,rfl⟩
      obtain ⟨m,rfl⟩ := e.surjective z
      rw [h1,h2]
      exact m.property

end Langlands.Stabilization.TwistedElliptic.FixedTate
