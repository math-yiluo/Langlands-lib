import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # A common torus for a geometric comparison modulo a lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialTate

open GroupScheme GeometricRoot Adelic
open EndoscopicTorus (geomTorusMap_comp latticeAction_comp)
open FixedTate (conjugate action_comp split realize_pairs)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F]
  {U V A B S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The map of covering tori in a resolution is injective on geometric cocharacters. -/
theorem stable_injective {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i) :
    Function.Injective fun z : X R.Ssc => z ≫ geomTorusMap R.f := by
  let e : R.Ssc ⟶ R.T := Additive.ofMul (R.f ≫ R.r)
  have : IsFinite R.πI.hom.hom.left := R.coverI.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dI.hom.hom.left := R.coverI.isDerivedSubgroup.1
  have : IsClosedImmersion (identityComponentι I ≫ i).hom.hom.left :=
    (IdentityComponent.isClosedSubgroup_identityComponentι I).comp R.closed
  have : IsFinite (R.πI ≫ R.dI ≫ identityComponentι I ≫ i).hom.hom.left := by
    change IsFinite (R.πI.hom.hom.left ≫ R.dI.hom.hom.left ≫
      (identityComponentι I ≫ i).hom.hom.left)
    infer_instance
  have hs : R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I ≫ i = CommGroupScheme.groupHom e ≫ R.t := by
    change _ = (R.f ≫ R.r) ≫ R.t
    rw [← R.square, ← Category.assoc, ← R.f_spec, Category.assoc, ← R.r_spec, Category.assoc]
  have : IsFinite (CommGroupScheme.groupHom (geomTorusMap (R.f ≫ R.r))).hom.hom.left := by
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F (AlgebraicClosure F)) (R.f ≫ R.r)).flip
      (isFinite_torusRestriction R.maxSsc.2.1 R.maxT.2.1
        (R.πI ≫ R.dI ≫ identityComponentι I ≫ i) e hs)
  intro x y h
  change x ≫ geomTorusMap R.f = y ≫ geomTorusMap R.f at h
  apply cocharacterMapInt_injective_of_isFinite (geomTorusMap (R.f ≫ R.r))
  change x ≫ geomTorusMap (R.f ≫ R.r) = y ≫ geomTorusMap (R.f ≫ R.r)
  rw [geomTorusMap_comp, ← Category.assoc, ← Category.assoc, h]

variable (m : geometric U ⟶ geometric B) (j : V.toGrp ⟶ B.toGrp) (f : A.toGrp ⟶ B.toGrp)
  (a : Gal F → (geometric U ⟶ geometric A))
  (ha : ∀ σ, conjugate σ m = m + a σ ≫ geomTorusMap f)
  (hf : Function.Injective fun z : X A => z ≫ geomTorusMap f)

/-- Agreement modulo the image on integral cocharacters. -/
private def matchingPairs : Submodule ℤ (X U × X V) where
  carrier := {t | ∃ z : X A, t.1 ≫ m = t.2 ≫ geomTorusMap j + z ≫ geomTorusMap f}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨z,hz⟩ ⟨t,ht⟩
    refine ⟨z + t,?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Preadditive.add_comp, hz, ht]
    abel
  smul_mem' := by
    rintro n x ⟨z,hz⟩
    refine ⟨n • z,?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Preadditive.zsmul_comp, hz, smul_add]

include ha in
private theorem stable (σ : Gal F) (x : X U × X V) (hx : x ∈ matchingPairs m j f) :
    (latticeAction U σ x.1,latticeAction V σ x.2) ∈ matchingPairs m j f := by
  obtain ⟨z,hz⟩ := hx
  have h := congrArg (latticeAction B σ) hz
  rw [action_comp, ha, Preadditive.comp_add, map_add, latticeAction_comp, latticeAction_comp] at h
  refine ⟨latticeAction A σ z - latticeAction U σ x.1 ≫ a σ, ?_⟩
  rw [Preadditive.sub_comp, Category.assoc, ← add_sub_assoc, ← h, add_sub_cancel_right]

include hf in
private theorem factor [NumberField F] (hS : IsTorus S.toGrp) (d : geometric S ⟶ geometric B)
    (hd : ∀ x : X S, ∃ y : X A, y ≫ geomTorusMap f = x ≫ d) :
    ∃ k : geometric S ⟶ geometric A, k ≫ geomTorusMap f = d := by
  choose t ht using hd
  let l : X S →+ X A :=
    { toFun := t
      map_zero' := by
        apply hf
        change t 0 ≫ geomTorusMap f = 0 ≫ geomTorusMap f
        rw [ht, Limits.zero_comp, Limits.zero_comp]
      map_add' := by
        intro x y
        apply hf
        change t (x+y) ≫ geomTorusMap f = (t x + t y) ≫ geomTorusMap f
        rw [Preadditive.add_comp, ht, ht, ht, Preadditive.add_comp] }
  obtain ⟨k,hk⟩ := (split hS).exists_hom_of_cocharacterMap l.toIntLinearMap
  refine ⟨k,(split hS).hom_ext_of_cocharacters_over_field (fun x => ?_)⟩
  rw [← Category.assoc, hk]
  exact ht x

include ha hf in
private theorem conjugate_lift [NumberField F] (hS : IsTorus S.toGrp) (p : S.toGrp ⟶ U.toGrp)
    (q : S.toGrp ⟶ V.toGrp) (k : geometric S ⟶ geometric A)
    (hk : geomTorusMap p ≫ m = geomTorusMap q ≫ geomTorusMap j + k ≫ geomTorusMap f)
    (σ : Gal F) : conjugate σ k = k + geomTorusMap p ≫ a σ := by
  apply (split hS).hom_ext_of_cocharacters_over_field
  intro y
  have hs : Function.Surjective (latticeAction S σ) :=
    fun z => ⟨latticeAction S σ⁻¹ z, (latticeAction S).self_inv_apply σ z⟩
  obtain ⟨x,rfl⟩ := hs y
  have h (x : X S) : (x ≫ geomTorusMap p) ≫ m =
      (x ≫ geomTorusMap q) ≫ geomTorusMap j + (x ≫ k) ≫ geomTorusMap f := by
    rw [Category.assoc, hk, Preadditive.comp_add, Category.assoc, Category.assoc]
  have he := congrArg (latticeAction B σ) (h x)
  rw [action_comp, ha, latticeAction_comp, Preadditive.comp_add, h,
    map_add, latticeAction_comp, latticeAction_comp, latticeAction_comp, action_comp σ x k] at he
  apply hf
  change (_ ≫ _) ≫ geomTorusMap f = (_ ≫ _) ≫ geomTorusMap f
  rw [Preadditive.comp_add, ← Category.assoc, Preadditive.add_comp, Category.assoc _ (a σ)]
  exact (add_left_cancel (a := (latticeAction S σ x ≫ geomTorusMap q) ≫ geomTorusMap j)
    (by rw [← add_assoc]; exact he)).symm

include ha hf in
/-- Lift a matching pair to one anisotropic torus. The geometric difference factors
through `f` and its lift satisfies the prescribed Galois correction. -/
theorem common [NumberField F] (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)
    (hu : IsAnisotropic U.toGrp) (hv : IsAnisotropic V.toGrp)
    (ν : X U) (ν' : X V) (hν : ν ≫ m = ν' ≫ geomTorusMap j) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (p : S.toGrp ⟶ U.toGrp)
      (q : S.toGrp ⟶ V.toGrp) (x : X S) (k : geometric S ⟶ geometric A),
      IsTorus S.toGrp ∧ IsAnisotropic S.toGrp ∧ x ≫ geomTorusMap p = ν ∧ x ≫ geomTorusMap q = ν' ∧
      geomTorusMap p ≫ m = geomTorusMap q ≫ geomTorusMap j + k ≫ geomTorusMap f ∧
      ∀ σ, conjugate σ k = k + geomTorusMap p ≫ a σ := by
  obtain ⟨S,p,q,hS,hs,hpq⟩ :=
    realize_pairs hU hV hu hv (matchingPairs m j f) (stable m j f a ha)
  have hm : (ν,ν') ∈ matchingPairs m j f := by
    refine ⟨0, ?_⟩
    rw [Limits.zero_comp, add_zero]
    exact hν
  obtain ⟨x,hx,hx'⟩ := (hpq ν ν').mp hm
  obtain ⟨k,hk⟩ := factor f hf hS (geomTorusMap p ≫ m - geomTorusMap q ≫ geomTorusMap j)
    (fun y => by
      obtain ⟨z,hz⟩ := (hpq _ _).mpr ⟨y,rfl,rfl⟩
      refine ⟨z,?_⟩
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
      exact (eq_sub_iff_add_eq').mpr hz.symm)
  have h := (eq_sub_iff_add_eq'.mp hk).symm
  exact ⟨S,p,q,x,k,hS,hs,hx,hx',h,conjugate_lift m j f a ha hf hS p q k h⟩

end Langlands.Stabilization.TwistedElliptic.SpecialTate
