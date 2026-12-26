import Langlands.Stabilization.TwistedElliptic.EndoscopicAutomorphism
import Langlands.Stabilization.TwistedElliptic.PrenormTransport

/-! # Transport of the stable centralizer in an endoscopic group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer GroupScheme.GaloisPointComparison
open GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableGroupTransport

/-- Membership in the product of two subgroups. -/
def ProductMem {M : Type*} [Group M] (A B : Subgroup M) (x : M) : Prop :=
  ∃ z ∈ A, ∃ d ∈ B, z * d = x

private theorem product_iff {M N : Type*} [Group M] [Group N] (e : M ≃* N)
    {A B : Subgroup M} {A' B' : Subgroup N}
    (ha : ∀ x, x ∈ A ↔ e x ∈ A') (hb : ∀ x, x ∈ B ↔ e x ∈ B') (x : M) :
    ProductMem A B x ↔ ProductMem A' B' (e x) := by
  constructor
  · rintro ⟨z,hz,d,hd,rfl⟩
    exact ⟨_, (ha z).mp hz, _, (hb d).mp hd, (map_mul e z d).symm⟩
  · rintro ⟨z,hz,d,hd,h⟩
    obtain ⟨z,rfl⟩ := e.surjective z
    obtain ⟨d,rfl⟩ := e.surjective d
    exact ⟨z, (ha z).mpr hz, d, (hb d).mpr hd, e.injective ((map_mul e z d).trans h)⟩

variable {k : Type u} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {G H C C' : GroupScheme (Spec (CommRingCat.of k))}

/-- The central points lying in the range of `c`. -/
def central (c : C ⟶ G) := center G ⊓ SubgroupFunctor.range c

/-- The range of the identity component of the source of `c`. -/
def neutral [Smooth C.X.hom] [IsAffineHom C.X.hom] (c : C ⟶ G) :=
  SubgroupFunctor.range (identityComponentι C ≫ c)

section
variable [Smooth C.X.hom] [IsAffineHom C.X.hom] [Smooth C'.X.hom] [IsAffineHom C'.X.hom]

private theorem same_neutral {c : C ⟶ G} {c' : C' ⟶ G} {A : SubgroupFunctor G}
    (hc : A.IsRepresentedBy c) (hc' : A.IsRepresentedBy c') : neutral c = neutral c' := by
  unfold neutral
  rw [← hc.identityComponentIso_hom_comp hc', SubgroupFunctor.range_iso_comp]

private theorem product_iso (e : G ≅ H) {c : C ⟶ G} {c' : C' ⟶ H}
    {f : G ⟶ G} {g : H ⟶ H} (hc : (endomorphismFixedSubgroup f).IsRepresentedBy c)
    (hc' : (endomorphismFixedSubgroup g).IsRepresentedBy c')
    (he : f ≫ e.hom = e.hom ≫ g) (x : rationalPoints G) :
    ProductMem ((central c).carrier pt) ((neutral c).carrier pt) x ↔
      ProductMem ((central c').carrier pt) ((neutral c').carrier pt) (rationalPoints.mapEquiv e x) := by
  have hfg : (endomorphismFixedSubgroup f).comap e.inv = endomorphismFixedSubgroup g := by
    have hh : e.inv ≫ f = g ≫ e.inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
    ext U z
    rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom, hh, Grp.comp_hom_hom, ← Category.assoc]
    exact cancel_mono e.inv.hom.hom
  have hce := hc.comp_iso e
  rw [hfg] at hce
  have hn := same_neutral hce hc'
  have hn' : neutral c' = (neutral c).comap e.inv := by
    rw [← hn, neutral, ← Category.assoc]
    have : Mono c.hom.hom := hc.1
    have hr : (neutral c).IsRepresentedBy (identityComponentι C ≫ c) := by
      refine ⟨?_,rfl⟩
      rw [Grp.comp_hom_hom]
      have : Mono (identityComponentι C).hom.hom := Over.mono_of_mono_left _
      infer_instance
    exact (hr.comp_iso e).2
  have hc'' : SubgroupFunctor.range c' = (SubgroupFunctor.range c).comap e.inv := by
    rw [hc'.2, hc.2, hfg]
  apply product_iff
  · intro z
    change (z ∈ (center G).carrier pt ∧ z ∈ (SubgroupFunctor.range c).carrier pt) ↔
      ((z ≫ e.hom.hom.hom) ∈ (center H).carrier pt ∧
        (z ≫ e.hom.hom.hom) ∈ (SubgroupFunctor.range c').carrier pt)
    rw [mem_center_comp_iso_iff, hc'', SubgroupFunctor.mem_comap, Category.assoc,
      ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  · intro z
    rw [hn', SubgroupFunctor.mem_comap, rationalPoints.mapEquiv_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

end

variable [CharZero k] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

private theorem stable_product (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (x : G.affinePoints (CommAlgCat.of k K)) :
    let U := (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k K))
    let c := (full hG θ p).hom
    x ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier U ↔
      ProductMem ((central c).carrier U) ((neutral c).carrier U) x := by
  dsimp only
  have he : twistedCenter θ = central (full hG θ p).hom := by
    unfold central twistedCenter
    rw [(full hG θ p).represents.2]
    ext U z
    exact and_congr_right fun hz => mem_fixed_iff_of_mem_center θ p hz
  have h := (stableCentralizer hG θ p).2.2.2.2.1 K x
  rw [he] at h
  exact h

/-- Over an algebraically closed field, the stable centralizer is the product of its central
and neutral parts on rational points. -/
theorem stable_points_product [IsAlgClosed k] (x : rationalPoints G) :
    x ∈ stablePoints hG θ p ↔
    ProductMem ((central (full hG θ p).hom).carrier pt) ((neutral (full hG θ p).hom).carrier pt) x := by
  let U := (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k k))
  have hm (A : SubgroupFunctor G) (z : rationalPoints G) :
      z ∈ A.carrier pt ↔ rationalCoeffEquiv k G z ∈ A.carrier U := by
    let e := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k
    change _ ↔ e.hom ≫ z ∈ A.carrier U
    refine ⟨fun h => A.comp_mem e.hom h, ?_⟩
    intro h
    simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using A.comp_mem e.inv h
  exact (hm (SubgroupFunctor.range (stableι hG θ p)) x).trans
    ((stable_product hG θ p k _).trans
      (product_iff (rationalCoeffEquiv k G) (hm _) (hm _) x).symm)

private theorem stable_iso [IsAlgClosed k] (hH : IsConnectedReductive H) (θ₂ : H ≅ H)
    (q : rationalPoints H) (e : G ≅ H)
    (he : (adjointAt θ p).hom ≫ e.hom = e.hom ≫ (adjointAt θ₂ q).hom) (x : rationalPoints G) :
    x ∈ stablePoints hG θ p ↔ rationalPoints.mapEquiv e x ∈ stablePoints hH θ₂ q := by
  rw [stable_points_product, stable_points_product]
  exact product_iso e (full hG θ p).represents (full hH θ₂ q).represents he x

end StableGroupTransport

open StableGroupTransport

section

variable {F : Type u} [Field F] [CharZero F]

/-- The stable centralizer of the identity twist at a geometric point, after
base change to the algebraic closure. -/
private def stab (H : GroupScheme (Spec (CommRingCat.of F))) (h : IsConnectedReductive (overClosure H))
    (p : Geom H) : Subgroup (Geom H) :=
  (rationalPoints.map (stableι h (Iso.refl _) ((geomEquiv H).symm p))).range.map
    (geomEquiv H).toMonoidHom

private theorem mem_stab {H : GroupScheme (Spec (CommRingCat.of F))}
    (h : IsConnectedReductive (overClosure H)) (p z : Geom H) :
    z ∈ stab H h p ↔ (geomEquiv H).symm z ∈ stablePoints h (Iso.refl _) ((geomEquiv H).symm p) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (geomEquiv H).symm (geomEquiv H x) ∈ _
    rwa [MulEquiv.symm_apply_apply]
  · exact fun hz => ⟨_, hz, (geomEquiv H).apply_symm_apply z⟩

private theorem stab_conj {H : GroupScheme (Spec (CommRingCat.of F))}
    (h : IsConnectedReductive (overClosure H)) (y z p : Geom H) :
    z ∈ stab H h (y⁻¹ * p * y) ↔ y * z * y⁻¹ ∈ stab H h p := by
  rw [mem_stab, mem_stab, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  set y' := (geomEquiv H).symm y
  set p' := (geomEquiv H).symm p
  set z' := (geomEquiv H).symm z
  have he : (adjointAt (Iso.refl _) (y'⁻¹ * p' * y')).hom ≫ ((overClosure H).innerIso y').hom =
      ((overClosure H).innerIso y').hom ≫ (adjointAt (Iso.refl _) p').hom := by
    simp only [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    rw [← innerIso_mul_hom, ← innerIso_mul_hom, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hz := stable_iso h (Iso.refl _) (y'⁻¹ * p' * y') h (Iso.refl _) p' ((overClosure H).innerIso y') he z'
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, comp_innerIso_hom,
    constantPoint_self] at hz
  exact hz

omit [CharZero F] in
/-- Geometric points of a base change are compatible with the morphism on points. -/
theorem geomEquiv_symm_onPoints {H H' : GroupScheme (Spec (CommRingCat.of F))} (e : H ⟶ H')
    (z : Geom H) : (geomEquiv H').symm (onPoints e z) =
      rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map e)
        ((geomEquiv H).symm z) := by
  apply (geomEquiv H').injective
  rw [MulEquiv.apply_symm_apply]
  have hx := baseChangeCoeffEquiv_map F (AlgebraicClosure F) e ((geomEquiv H).symm z)
  change geomEquiv H' _ = onPoints e (geomEquiv H ((geomEquiv H).symm z)) at hx
  rw [MulEquiv.apply_symm_apply] at hx
  exact hx.symm

private theorem stab_iso {H H' : GroupScheme (Spec (CommRingCat.of F))}
    (h : IsConnectedReductive (overClosure H)) (h' : IsConnectedReductive (overClosure H'))
    (e : H ≅ H') (z p : Geom H) :
    z ∈ stab H h p ↔ onPoints e.hom z ∈ stab H' h' (onPoints e.hom p) := by
  rw [mem_stab, mem_stab, geomEquiv_symm_onPoints, geomEquiv_symm_onPoints]
  set E := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e
  have he : (adjointAt (Iso.refl _) ((geomEquiv H).symm p)).hom ≫ E.hom =
      E.hom ≫ (adjointAt (Iso.refl _) (rationalPoints.mapEquiv E ((geomEquiv H).symm p))).hom := by
    simp only [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    exact innerIso_hom_comp E.hom _
  exact stable_iso h (Iso.refl _) _ h' (Iso.refl _) _ E he _

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))

omit [CharZero F] in
private theorem central_symm {H : GroupScheme (Spec (CommRingCat.of F))} {c : Geom H}
    (hc : IsCentralPoint c) : (geomEquiv H).symm c ∈ (center (overClosure H)).carrier pt := by
  rw [center_baseChange]
  apply (HomScheme.mem_baseChange_basePoints_iff (toAlgebraicClosure F) (center H) _).mpr
  change geomEquiv H ((geomEquiv H).symm c) ∈ _
  rw [MulEquiv.apply_symm_apply]
  exact hc

private theorem stab_central {H : GroupScheme (Spec (CommRingCat.of F))}
    (h : IsConnectedReductive (overClosure H)) {c : Geom H} (hc : IsCentralPoint c)
    (z p : Geom H) : z ∈ stab H h (c * p) ↔ z ∈ stab H h p := by
  rw [mem_stab, mem_stab, map_mul]
  have hi : ((overClosure H).innerIso ((geomEquiv H).symm c)).hom = 𝟙 _ := by
    apply hom_ext_points
    intro U x
    have hU : (overClosure H).constantPoint ((geomEquiv H).symm c) U ∈
        (center (overClosure H)).carrier U := (center _).comp_mem _ (central_symm hc)
    rw [comp_innerIso_hom, Grp.id_hom_hom, Category.comp_id, (commute_of_mem_center hU x).eq,
      mul_inv_cancel_right]
  have he : (adjointAt (Iso.refl _) ((geomEquiv H).symm c * (geomEquiv H).symm p)).hom ≫
      (Iso.refl (overClosure H)).hom =
      (Iso.refl (overClosure H)).hom ≫ (adjointAt (Iso.refl _) ((geomEquiv H).symm p)).hom := by
    simp only [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rw [innerIso_mul_hom, hi, Category.comp_id]
  have hz := stable_iso h (Iso.refl _) _ h (Iso.refl _) _ (Iso.refl _) he ((geomEquiv H).symm z)
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom,
    Category.comp_id] at hz
  exact hz

end

namespace EllipticEndoscopy

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A B : EllipticEndoscopy L)

/-- The endoscopic group stays connected reductive over the algebraic closure. -/
theorem geomReductive : IsConnectedReductive (overClosure A.M.group) :=
  connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) A.M.group A.M.reductive

/-- Membership in the stable centralizer, read on rational points of the base change. -/
theorem mem_stableGroup_iff (z p : Geom A.M.group) :
    z ∈ A.stableGroup p ↔ (geomEquiv A.M.group).symm z ∈
      stablePoints A.geomReductive (Iso.refl _) ((geomEquiv A.M.group).symm p) :=
  mem_stab A.geomReductive p z

/-- Conjugating the point conjugates its stable centralizer. -/
theorem mem_stableGroup_conj (y z p : Geom A.M.group) :
    z ∈ A.stableGroup (y⁻¹ * p * y) ↔ y * z * y⁻¹ ∈ A.stableGroup p :=
  stab_conj _ y z p

/-- An isomorphism of endoscopic groups carries stable centralizers to stable centralizers. -/
theorem mem_stableGroup_iso (e : A.M.group ≅ B.M.group) (z p : Geom A.M.group) :
    z ∈ A.stableGroup p ↔ onPoints e.hom z ∈ B.stableGroup (onPoints e.hom p) :=
  stab_iso _ _ e z p

/-- A central factor does not change the stable centralizer. -/
theorem stableGroup_central_mul {c : Geom A.M.group} (hc : IsCentralPoint c) (p : Geom A.M.group) :
    A.stableGroup (c * p) = A.stableGroup p :=
  Subgroup.ext fun z => stab_central _ hc z p

/-- Stable conjugacy in the central form is an equivalence on geometric points. -/
theorem stable_equivalence : Equivalence A.Stable := by
  constructor
  · intro p
    exact ⟨1, by group, fun σ => by rw [smul_one, inv_one, mul_one]; exact Subgroup.one_mem _⟩
  · rintro p q ⟨x, rfl, hx⟩
    refine ⟨x⁻¹, by group, fun σ => (A.mem_stableGroup_conj x _ p).mpr ?_⟩
    rw [smul_inv', inv_inv, show x * (x⁻¹ * σ • x) * x⁻¹ = (x * (σ • x)⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ (hx σ)
  · rintro p q r ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨x * y, by group, fun σ => ?_⟩
    rw [smul_mul', show x * y * (σ • x * σ • y)⁻¹ =
      (x * (y * (σ • y)⁻¹) * x⁻¹) * (x * (σ • x)⁻¹) by group]
    exact Subgroup.mul_mem _ ((A.mem_stableGroup_conj x _ p).mp (hy σ)) (hx σ)

/-- The restriction of stable conjugacy to rational points is an equivalence. -/
theorem stable_equivalence_points {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (D : TwistedInnerForm θ L) : Equivalence (fun p q : A.M.FPoints D => A.Stable p.val q.val) :=
  ⟨fun p => A.stable_equivalence.refl p.val, A.stable_equivalence.symm,
    A.stable_equivalence.trans⟩

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
