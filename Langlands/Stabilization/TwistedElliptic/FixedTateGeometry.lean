import Langlands.Stabilization.TwistedElliptic.FixedTateLattice
import Langlands.Stabilization.TwistedElliptic.MarkedTorusSteps
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport

/-! # The displacement on the fixed covering torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.FixedTate

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
  {S U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

section Conjugation

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "bc% " A:max => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) A

theorem exists_frame {X Y : Scheme.{u}} (d : Y ⟶ X) (a : Y ⟶ Y) (ha : a ≫ d = d)
    {M N : GroupScheme X} (f : (GroupScheme.baseChange d).obj M ⟶ (GroupScheme.baseChange d).obj N) :
    ∃ g : (GroupScheme.baseChange d).obj M ⟶ (GroupScheme.baseChange d).obj N,
      ∀ (W : Over Y) (z : W ⟶ ((GroupScheme.baseChange d).obj M).X),
        descentPoint d a ha N W (z ≫ g.hom.hom) = descentPoint d a ha M W z ≫ f.hom.hom :=
  ⟨_, descentPoint_comp_descentConjugate d a ha f⟩

def conjHom (σ : Gal F) (f : bc% G ⟶ bc% H) : bc% G ⟶ bc% H := (exists_frame (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f).choose

theorem conjHom_point (σ : Gal F) (f : bc% G ⟶ bc% H)
    (W : Over (Spec (CommRingCat.of K))) (z : W ⟶ (bc% G).X) :
    descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
        H W (z ≫ (conjHom σ f).hom.hom) =
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
        G W z ≫ f.hom.hom :=
  (exists_frame (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f).choose_spec W z

theorem conjHom_rational (σ : Gal F) (f : bc% G ⟶ bc% H)
    (z : rationalPoints (bc% G)) :
    rationalPoints.map (conjHom σ f) (GaloisPointComparison.rationalConjugate F K G σ z) =
      GaloisPointComparison.rationalConjugate F K H σ (rationalPoints.map f z) := by
  apply descentPoint_injective (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H (Over.mk (𝟙 _))
  rw [rationalPoints.map_apply, conjHom_point, GaloisPointComparison.descentPoint_rationalConjugate,
    GaloisPointComparison.descentPoint_rationalConjugate, rationalPoints.map_apply, Category.assoc]

theorem transport_comp {X Y : Scheme.{u}} (d : Y ⟶ X) (a : Y ⟶ Y) (ha : a ≫ d = d)
    {M N : CommGroupScheme X}
    (f g : (CommGroupScheme.baseChange d).obj M ⟶ (CommGroupScheme.baseChange d).obj N)
    (hg : ∀ (W : Over Y) (z : W ⟶ ((GroupScheme.baseChange d).obj M.toGrp).X),
      descentPoint d a ha N.toGrp W (z ≫ (CommGroupScheme.groupHom g).hom.hom) =
        descentPoint d a ha M.toGrp W z ≫ (CommGroupScheme.groupHom f).hom.hom)
    (x : cocharacterLattice ((CommGroupScheme.baseChange d).obj M)) :
    cocharacterLattice.transport d a ha N (x ≫ f) = cocharacterLattice.transport d a ha M x ≫ g := by
  apply CommGroupScheme.hom_ext_points
  intro W z
  apply descentPoint_injective d a ha N.toGrp W
  rw [comp_groupHom_comp, hg, cocharacterLattice.descentPoint_transport,
    cocharacterLattice.descentPoint_transport, comp_groupHom_comp]

end Conjugation

/-- Galois conjugation of geometric torus maps. -/
abbrev conjugate (σ : Gal F) (f : geometric S ⟶ geometric U) : geometric S ⟶ geometric U :=
  Additive.ofMul (conjHom σ (CommGroupScheme.groupHom f))

theorem groupHom_conjugate (σ : Gal F) (f : geometric S ⟶ geometric U) :
    CommGroupScheme.groupHom (conjugate σ f) = conjHom σ (CommGroupScheme.groupHom f) := rfl

theorem action_comp (σ : Gal F) (x : X S) (f : geometric S ⟶ geometric U) :
    latticeAction U σ (x ≫ f) = latticeAction S σ x ≫ conjugate σ f :=
  transport_comp (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    f (conjugate σ f) (conjHom_point σ (CommGroupScheme.groupHom f)) x

theorem conjugate_at (σ : Gal F) (f : geometric S ⟶ geometric U) (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (conjugate σ f)) (σ • x) =
      σ • atGeom (CommGroupScheme.groupHom f) x := by
  obtain ⟨z,rfl⟩ := (geomEquiv S.toGrp).surjective x
  have hg (A : GroupScheme (Spec (CommRingCat.of F))) (a : rationalPoints (overClosure A)) :
      geomEquiv A (GaloisPointComparison.rationalConjugate F K A σ a) = σ • geomEquiv A a :=
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K A σ a
  rw [groupHom_conjugate]
  unfold atGeom
  rw [← hg, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ← hg]
  exact congrArg (geomEquiv U.toGrp)
    (conjHom_rational σ (CommGroupScheme.groupHom f) z)

theorem at_add (f g : geometric S ⟶ geometric U) (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (f + g)) x =
      atGeom (CommGroupScheme.groupHom f) x * atGeom (CommGroupScheme.groupHom g) x := by
  unfold atGeom
  rw [← map_mul]
  congr 1
  change _ ≫ (f.toMul * g.toMul).hom.hom = (_ ≫ f.toMul.hom.hom) * (_ ≫ g.toMul.hom.hom)
  simp [MonObj.comp_mul]

theorem at_comp (f : geometric S ⟶ geometric U) (g : geometric U ⟶ geometric V)
    (x : Geom S.toGrp) : atGeom (CommGroupScheme.groupHom (f ≫ g)) x =
      atGeom (CommGroupScheme.groupHom g) (atGeom (CommGroupScheme.groupHom f) x) :=
  WeylPoints.atGeom_comp' _ _ _

theorem at_base (f : S.toGrp ⟶ U.toGrp) (x : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (geomTorusMap f)) x = onPoints f x :=
  (WeylPoints.onPoints_eq_atGeom f x).symm

variable {I J : PreIndex L} {w : I.TorusMap J} (b : I.Lift J w) (B : b.Correction)

abbrev move : geometric I.T.Usc ⟶ geometric J.T.R.Tsc :=
  geomTorusMap I.T.j ≫ Additive.ofMul b.b.hom

abbrev step (J : PreIndex L) : geometric J.P.A ⟶ geometric J.T.R.Tsc :=
  geomTorusMap (J.P.i ≫ J.T.j)

abbrev correction (σ : Gal F) : geometric I.T.Usc ⟶ geometric J.P.A :=
  geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r ≫ Additive.ofMul (B.Z σ)

theorem step_injective (J : PreIndex L) :
    Function.Injective fun x : X J.P.A => x ≫ step J := by
  intro x y h
  change x ≫ geomTorusMap (J.P.i ≫ J.T.j) = y ≫ geomTorusMap (J.P.i ≫ J.T.j) at h
  rw [geomTorusMap_comp, ← Category.assoc, ← Category.assoc] at h
  exact J.P.injective (J.T.j_comp_injective h)

variable [NumberField F]

theorem split (hS : IsTorus S.toGrp) : IsSplitTorus (geometric S).toGrp :=
  AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS

omit [NumberField F] in
theorem fixed_point (T : EndoscopicTorus L) (x : Geom T.Usc.toGrp) :
    onPoints T.R.v (onPoints T.R.r (onPoints T.j x)) = 1 := by
  rw [← StableIndexCount.onPoints_comp]
  change (x ≫ T.j.hom.hom) ≫ (T.R.r ≫ T.R.v).hom.hom = 1
  rw [Category.assoc, T.fixed_zero]

omit [NumberField F] in
theorem move_at (x : Geom I.T.Usc.toGrp) :
    atGeom (CommGroupScheme.groupHom (move b)) x = geomIso b.b (onPoints I.T.j x) := by
  unfold move
  rw [at_comp, at_base]
  rfl

/-- The discrepancy restricted to the fixed torus factors through the pre-endoscopic torus. -/
theorem move_conjugate (σ : Gal F) :
    conjugate σ (move b) = move b + correction b B σ ≫ step J := by
  have he : conjugate σ (move b) ≫ geomTorusMap J.T.R.r =
      (move b + correction b B σ ≫ step J) ≫ geomTorusMap J.T.R.r := by
    apply WeylPoints.hom_ext_atGeom (split I.T.torusUsc) J.T.geom_split
    intro z
    obtain ⟨x,rfl⟩ := MulAction.surjective σ z
    rw [at_comp, at_base, conjugate_at, move_at, onPoints_smul, b.cover,
      at_comp, at_base, at_add, move_at, map_mul, b.cover, onPoints_smul, onPoints_smul]
    unfold step correction
    rw [at_comp, at_base, at_comp, at_base, at_comp, at_base, onPoints_smul, onPoints_smul]
    have h := B.displacement σ (onPoints I.T.R.r (onPoints I.T.j x))
    rw [fixed_point, smul_one, show atGeom (B.V σ) 1 = 1 by simp [atGeom], mul_one] at h
    exact (div_eq_iff_eq_mul'.mp h)
  apply (split I.T.torusUsc).hom_ext_of_cocharacters_over_field
  intro x
  apply J.T.r_injective
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, he]

/-- The lattice of pairs which match up to a pre-endoscopic cocharacter. -/
def relation : Submodule ℤ (X I.T.Usc × X J.T.Usc) where
  carrier := {t | ∃ z : X J.P.A, t.1 ≫ move b = t.2 ≫ geomTorusMap J.T.j + z ≫ step J}
  zero_mem' := by
    refine ⟨0,?_⟩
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

include B in
theorem relation_stable (σ : Gal F) (x : X I.T.Usc × X J.T.Usc) (hx : x ∈ relation b) :
    (latticeAction I.T.Usc σ x.1, latticeAction J.T.Usc σ x.2) ∈ relation b := by
  obtain ⟨z,hz⟩ := hx
  have h := congrArg (latticeAction J.T.R.Tsc σ) hz
  rw [action_comp, move_conjugate b B, Preadditive.comp_add, map_add, latticeAction_comp] at h
  have hu : latticeAction J.T.R.Tsc σ (z ≫ step J) = latticeAction J.P.A σ z ≫ step J :=
    latticeAction_comp _ _ _
  rw [hu] at h
  refine ⟨latticeAction J.P.A σ z - latticeAction I.T.Usc σ x.1 ≫ correction b B σ, ?_⟩
  rw [Preadditive.sub_comp, Category.assoc, ← add_sub_assoc, ← h, add_sub_cancel_right]

/-- A geometric map that lands in the pre-lattice on cocharacters factors through the
pre-endoscopic torus. -/
theorem factor (J : PreIndex L) (hS : IsTorus S.toGrp) (d : geometric S ⟶ geometric J.T.R.Tsc)
    (hd : ∀ x : X S, ∃ y : X J.P.A, y ≫ step J = x ≫ d) :
    ∃ k : geometric S ⟶ geometric J.P.A, k ≫ step J = d := by
  choose t ht using hd
  let l : X S →+ X J.P.A :=
    { toFun := t
      map_zero' := by
        apply step_injective J
        change t 0 ≫ step J = 0 ≫ step J
        rw [ht, Limits.zero_comp, Limits.zero_comp]
      map_add' := by
        intro x y
        apply step_injective J
        change t (x+y) ≫ step J = (t x + t y) ≫ step J
        rw [Preadditive.add_comp, ht, ht, ht, Preadditive.add_comp] }
  obtain ⟨k,hk⟩ := (split hS).exists_hom_of_cocharacterMap l.toIntLinearMap
  refine ⟨k,(split hS).hom_ext_of_cocharacters_over_field (fun x => ?_)⟩
  rw [← Category.assoc, hk]
  exact ht x

/-- The geometric correction satisfies the same Galois difference equation as the
restricted displacement. -/
theorem conjugate_factor (hS : IsTorus S.toGrp) (p : S.toGrp ⟶ I.T.Usc.toGrp)
    (q : S.toGrp ⟶ J.T.Usc.toGrp) (k : geometric S ⟶ geometric J.P.A)
    (hk : geomTorusMap p ≫ move b = geomTorusMap q ≫ geomTorusMap J.T.j + k ≫ step J)
    (σ : Gal F) : conjugate σ k = k + geomTorusMap p ≫ correction b B σ := by
  apply (split hS).hom_ext_of_cocharacters_over_field
  intro y
  have hs : Function.Surjective (latticeAction S σ) :=
    fun z => ⟨latticeAction S σ⁻¹ z, (latticeAction S).self_inv_apply σ z⟩
  obtain ⟨x,rfl⟩ := hs y
  have h (x : X S) : (x ≫ geomTorusMap p) ≫ move b =
      (x ≫ geomTorusMap q) ≫ geomTorusMap J.T.j + (x ≫ k) ≫ step J := by
    rw [Category.assoc, hk, Preadditive.comp_add, Category.assoc, Category.assoc]
  have he := congrArg (latticeAction J.T.R.Tsc σ) (h x)
  unfold step at he
  rw [action_comp, move_conjugate b B, latticeAction_comp, Preadditive.comp_add, h,
    map_add, latticeAction_comp, latticeAction_comp, latticeAction_comp, action_comp σ x k] at he
  apply step_injective J
  change (_ ≫ _) ≫ step J = (_ ≫ _) ≫ step J
  rw [Preadditive.comp_add, ← Category.assoc, Preadditive.add_comp, Category.assoc _ (correction b B σ)]
  exact (add_left_cancel (a := (latticeAction S σ x ≫ geomTorusMap q) ≫ geomTorusMap J.T.j)
    (by rw [← add_assoc]; exact he)).symm

/-- Two rational maps from one anisotropic torus, together with a geometric correction
and its Galois law, resolving a given pair of matching cocharacters. -/
theorem common (hI : I.Good) (hJ : J.Good) (ν : X I.T.Usc) (ν' : X J.T.Usc)
    (hν : b.MatchesFixed ν ν') :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (p : S.toGrp ⟶ I.T.Usc.toGrp)
      (q : S.toGrp ⟶ J.T.Usc.toGrp) (x : X S) (k : geometric S ⟶ geometric J.P.A),
      IsTorus S.toGrp ∧ IsAnisotropic S.toGrp ∧ x ≫ geomTorusMap p = ν ∧ x ≫ geomTorusMap q = ν' ∧
      geomTorusMap p ≫ move b = geomTorusMap q ≫ geomTorusMap J.T.j + k ≫ step J ∧
      ∀ σ, conjugate σ k = k + geomTorusMap p ≫ correction b B σ := by
  obtain ⟨S,p,q,hS,ha,hpq⟩ := realize_pairs I.T.torusUsc J.T.torusUsc hI.1 hJ.1
    (relation b) (relation_stable b B)
  have hm : (ν,ν') ∈ relation b := by
    refine ⟨0,?_⟩
    rw [Limits.zero_comp, add_zero]
    change ν ≫ geomTorusMap I.T.j ≫ (Additive.ofMul b.b.hom : geometric I.T.R.Tsc ⟶ geometric J.T.R.Tsc) = ν' ≫ geomTorusMap J.T.j
    rw [← Category.assoc]
    exact congrArg Additive.ofMul hν
  obtain ⟨x,hx,hx'⟩ := (hpq ν ν').mp hm
  obtain ⟨k,hk⟩ := factor J hS (geomTorusMap p ≫ move b - geomTorusMap q ≫ geomTorusMap J.T.j)
    (fun y => by
      obtain ⟨z,hz⟩ := (hpq _ _).mpr ⟨y,rfl,rfl⟩
      refine ⟨z,?_⟩
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
      exact (eq_sub_iff_add_eq').mpr hz.symm)
  have h := (eq_sub_iff_add_eq'.mp hk).symm
  exact ⟨S,p,q,x,k,hS,ha,hx,hx',h,conjugate_factor b B hS p q k h⟩

end Langlands.Stabilization.TwistedElliptic.FixedTate
