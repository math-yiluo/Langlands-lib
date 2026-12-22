import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.HomScheme.ConjugationMap
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Reductive.Semisimple
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Transport of stable centralizers on geometric points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer GroupScheme.GaloisPointComparison

universe u

namespace PrenormTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def ProductMem {M : Type*} [Group M] (A B : Subgroup M) (x : M) : Prop :=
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

private def central (c : C ⟶ G) := center G ⊓ SubgroupFunctor.range c

private def neutral [Smooth C.X.hom] [IsAffineHom C.X.hom] (c : C ⟶ G) :=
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

variable {K : Type u} [Field K] (φ : k →+* K)

private theorem neutral_bc (c : C ⟶ G) :
    neutral ((GroupScheme.baseChange (IdentityComponent.specMap φ)).map c) =
      (neutral c).baseChange (IdentityComponent.specMap φ) := by
  unfold neutral
  rw [← SubgroupFunctor.range_baseChangeHom, Functor.map_comp,
    ← IdentityComponent.baseChangeIso_hom_identityComponentι,
    Category.assoc, SubgroupFunctor.range_iso_comp]

omit [Smooth C.X.hom] [IsAffineHom C.X.hom] in
private theorem central_bc (c : C ⟶ G) :
    central ((GroupScheme.baseChange (IdentityComponent.specMap φ)).map c) =
      (central c).baseChange (IdentityComponent.specMap φ) := by
  rw [central, center_baseChange, SubgroupFunctor.range_baseChangeHom, central,
    SubgroupFunctor.inf_baseChange]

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

private theorem stable_points_product [IsAlgClosed k] (x : rationalPoints G) :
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

private theorem stable_bc (h : IsConnectedReductive (overClosure G))
    (x : rationalPoints (overClosure G)) :
    geomEquiv G x ∈ geomStable hG θ p ↔
    x ∈ stablePoints h ((GroupScheme.baseChange (toAlgebraicClosure k)).mapIso θ)
      ((geomEquiv G).symm (geometricPoint p)) := by
  let φ := algebraMap k (AlgebraicClosure k)
  let b := toAlgebraicClosure k
  let E := GroupScheme.baseChange b
  let C := full hG θ p
  let D := full h (E.mapIso θ) ((geomEquiv G).symm (geometricPoint p))
  have he : E.map (adjointAt θ p).hom =
      (adjointAt (E.mapIso θ) ((geomEquiv G).symm (geometricPoint p))).hom := by
    change E.map (θ.hom ≫ (G.innerIso p).hom) =
      E.map θ.hom ≫ ((overClosure G).innerIso (rationalExtend k (AlgebraicClosure k) G p)).hom
    rw [Functor.map_comp, rationalExtend_eq_baseChangeBasePoint, baseChange_innerIso_hom]
  have hc := C.represents.baseChange b
  rw [FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange, he] at hc
  have hc' : central D.hom = (central C.hom).baseChange b := by
    rw [← central_bc φ, central, central, hc.2, D.represents.2]
  have hn : neutral D.hom = (neutral C.hom).baseChange b :=
    (same_neutral D.represents hc).trans (neutral_bc φ C.hom)
  rw [stable_points_product]
  change _ ↔ ProductMem ((central D.hom).carrier _) ((neutral D.hom).carrier _) x
  rw [hc', hn]
  exact (stable_product hG θ p (AlgebraicClosure k) (geomEquiv G x)).trans
    (product_iff (geomEquiv G) (HomScheme.mem_baseChange_basePoints_iff b (central C.hom))
      (HomScheme.mem_baseChange_basePoints_iff b (neutral C.hom)) x).symm

private theorem stable_conj [IsAlgClosed k] (y z : rationalPoints G) :
    z ∈ stablePoints hG θ (y⁻¹ * p * rationalPoints.mapEquiv θ y) ↔
      y * z * y⁻¹ ∈ stablePoints hG θ p := by
  let q := y⁻¹ * p * rationalPoints.mapEquiv θ y
  have he : (adjointAt θ q).hom ≫ (G.innerIso y).hom =
      (G.innerIso y).hom ≫ (adjointAt θ p).hom := by
    change (θ.hom ≫ (G.innerIso q).hom) ≫ (G.innerIso y).hom =
      (G.innerIso y).hom ≫ θ.hom ≫ (G.innerIso p).hom
    rw [Category.assoc, ← innerIso_mul_hom, ← Category.assoc (G.innerIso y).hom,
      innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom]
    have hy : y * q = p * (y ≫ θ.hom.hom.hom) := by
      unfold q
      rw [← mul_assoc, mul_inv_cancel_left]
      rfl
    rw [hy]
  have hz := stable_iso hG θ q hG θ p (G.innerIso y) he z
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, comp_innerIso_hom,
    constantPoint_self] at hz
  exact hz

private theorem stable_origin [IsAlgClosed k] (hH : IsConnectedReductive H) (θ₂ : H ≅ H)
    (e : G ≅ H) (o : rationalPoints H) (he : θ ≪≫ e = e ≪≫ θ₂ ≪≫ H.innerIso o)
    (z : rationalPoints G) :
    z ∈ stablePoints hG θ p ↔ rationalPoints.mapEquiv e z ∈
      stablePoints hH θ₂ (rationalPoints.mapEquiv e p * o) := by
  apply stable_iso
  change (θ.hom ≫ (G.innerIso p).hom) ≫ e.hom =
    e.hom ≫ θ₂.hom ≫ (H.innerIso (rationalPoints.mapEquiv e p * o)).hom
  have hh : θ.hom ≫ e.hom = e.hom ≫ θ₂.hom ≫ (H.innerIso o).hom :=
    congrArg Iso.hom he
  rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, hh, innerIso_mul_hom,
    Category.assoc, Category.assoc]
  rfl

private theorem mem_I (L : QuasiSplitChart k) (q z : Geom L.group) :
    z ∈ L.I q ↔ (geomEquiv L.group).symm z ∈
      stablePoints L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) := by
  change z ∈ (stablePoints L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm q)).map (geomEquiv L.group).toMonoidHom ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (geomEquiv L.group).symm (geomEquiv L.group x) ∈ _
    rwa [MulEquiv.symm_apply_apply]
  · exact fun h => ⟨_, h, (geomEquiv L.group).apply_symm_apply z⟩

omit [CharZero k] in
private theorem symm_geomIso (e : overClosure G ≅ overClosure H) (x : Geom G) :
    (geomEquiv H).symm (geomIso e x) = rationalPoints.mapEquiv e ((geomEquiv G).symm x) :=
  (geomEquiv H).symm_apply_apply _

/-- Twisted conjugation transports the stable subgroup by ordinary conjugation. -/
theorem I_conj (L : QuasiSplitChart k) (q y z : Geom L.group) :
    z ∈ L.I ((geomChart L.twist).conj y q) ↔ y * z * y⁻¹ ∈ L.I q := by
  change z ∈ L.I (y⁻¹ * q * geomIso L.twistClosure y) ↔ _
  rw [mem_I, mem_I, map_mul, map_mul, map_inv, symm_geomIso, map_mul, map_mul, map_inv]
  exact stable_conj L.reductiveClosure L.twistClosure _ _ _

variable {L : QuasiSplitChart k} {θ : G ≅ G} (D : TwistedInnerForm θ L)

/-- The inner-form identification carries the geometric stable subgroup onto `I`. -/
theorem I_phi (z : Geom G) :
    z ∈ geomStable hG θ p ↔ geomIso D.groupIso z ∈ L.I (D.phi (geometricPoint p)) := by
  have h := connectedReductiveFieldExtensionStatement k (AlgebraicClosure k) G hG
  have hb := stable_bc hG θ p h ((geomEquiv G).symm z)
  rw [MulEquiv.apply_symm_apply] at hb
  rw [hb, mem_I, TwistedInnerForm.phi, chartMap, map_mul, symm_geomIso, symm_geomIso]
  exact stable_origin h _ _ L.reductiveClosure L.twistClosure D.groupIso _ D.compatible _

section
omit [CharZero k]

private theorem origin_compat (θ₁ : G ≅ G) (θ₂ : H ≅ H) (e : G ≅ H)
    (o : rationalPoints H) (he : θ₁ ≪≫ e = e ≪≫ θ₂ ≪≫ H.innerIso o)
    (x : rationalPoints G) :
    rationalPoints.mapEquiv e (rationalPoints.mapEquiv θ₁ x) =
      o * rationalPoints.mapEquiv θ₂ (rationalPoints.mapEquiv e x) * o⁻¹ := by
  have hx := congrArg (fun i : G ≅ H => x ≫ i.hom.hom.hom) he
  simp only [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc] at hx
  rw [comp_innerIso_hom, constantPoint_self] at hx
  exact hx

private theorem geom_compat (x : Geom G) :
    geomIso D.groupIso (geomAut θ x) =
      D.origin * geomAut L.twist (geomIso D.groupIso x) * D.origin⁻¹ := by
  apply (geomEquiv L.group).symm.injective
  unfold geomAut
  rw [map_mul, map_mul, map_inv, symm_geomIso, symm_geomIso, symm_geomIso, symm_geomIso]
  exact origin_compat _ _ D.groupIso _ D.compatible _

private theorem geomAut_eq (x : Geom G) :
    geomAut θ x = G.affinePointsTarget θ.hom _ x := by
  have h := baseChangeCoeffEquiv_map k (AlgebraicClosure k) θ.hom ((geomEquiv G).symm x)
  change geomAut θ x = G.affinePointsTarget θ.hom _
    (geomEquiv G ((geomEquiv G).symm x)) at h
  rwa [MulEquiv.apply_symm_apply] at h

theorem phi_injective : Function.Injective D.phi := by
  intro x y h
  exact (geomIso D.groupIso).injective (mul_right_cancel h)

/-- The twisted-space map sends a transporter to its image under the group isomorphism. -/
theorem phi_endpoint (x : Geom G) :
    D.phi (endpoint θ p x) =
      (geomChart L.twist).conj (geomIso D.groupIso x) (D.phi (geometricPoint p)) := by
  change geomIso D.groupIso (endpoint θ p x) * D.origin =
    (geomIso D.groupIso x)⁻¹ * (geomIso D.groupIso (geometricPoint p) * D.origin) *
      geomAut L.twist (geomIso D.groupIso x)
  rw [endpoint, ← geomAut_eq, map_mul, map_mul, map_inv, geom_compat]
  group

end

end PrenormTransport

end Langlands.Stabilization.TwistedElliptic
