import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleInputs
import Langlands.Stabilization.TwistedElliptic.PreservedTori
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Rational.SplitUnipotentTransport
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport

/-! # Transporters of admissible tori in a quasi-split chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace AmbientTori

open private conjugate_tori from Langlands.Stabilization.TwistedElliptic.PreservedTori
open private mem_closure_iff fixed_of_mem_I from Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof

section Pinned

open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.Geometry.Building.ChevalleyWeylAlignment
open SplitPinning

variable {k : Type u} [Field k] [Infinite k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "H₀" => SubgroupFunctor.carrier (SubgroupFunctor.range (SplitPinning.inclusion p))
  (Over.mk (𝟙 (Spec (CommRingCat.of k))))

/-- A pinned automorphism fixing the coset of a normalizer point has a fixed
representative in that coset. -/
theorem fixed_representative (θ : p.Iso p) (n : rationalPoints G)
    (hn : ∀ t : rationalPoints G, t ∈ H₀ ↔ n * t * n⁻¹ ∈ H₀)
    (hc : ∀ t ∈ H₀, t * (n⁻¹ * rationalPoints.map θ.groupIso.hom n) =
      (n⁻¹ * rationalPoints.map θ.groupIso.hom n) * t) :
    ∃ t ∈ H₀, rationalPoints.map θ.groupIso.hom (n * t) = n * t := by
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  let : p.rootDatum.IsReduced := p.isReduced
  let : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    SplitExistence.ChevalleyData.isTorsionFree_weight p.rootDatum
  let : Fintype p.rootIndex := Fintype.ofFinite _
  have h := normalizerPointsInfiniteField k G p.isConnectedReductive p.torus p.inclusion
    (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus).1
  let N : normalizerPoints p.inclusion := ⟨n, by rw [h.1]; exact hn⟩
  let f := rationalPoints.map θ.groupIso.hom
  have hz : n⁻¹ * f n ∈ H₀ := by
    rw [← p.centralizerPoints_eq_range, h.2]
    exact Subgroup.mem_centralizer_iff.mpr hc
  obtain ⟨w, hw⟩ := p.exists_normalizerRootIndexPerm_eq N
  let m := pinnedWeylRepresentative p w
  have ht : n⁻¹ * (m : rationalPoints G) ∈ H₀ := by
    rw [← p.centralizerPoints_eq_range]
    exact inv_mul_mem_centralizerPoints (p := p) (n := N) (n' := m)
      (hw.trans (normalizerRootIndexPerm_pinnedWeylRepresentative (p := p) w).symm)
  have hft : f (n⁻¹ * (m : rationalPoints G)) ∈ H₀ := by
    rw [← p.levi_positiveCorootGm] at ht ⊢
    exact map_mem_levi_of_comp θ.groupIso θ.positiveCorootGm_comp ht
  let m' : normalizerPoints p.inclusion :=
    (((reducedWord p.base w).map θ.simpleIndex).map p.titsNormalizerPoint).prod
  have hm' : f m = (m' : rationalPoints G) := θ.map_pinnedWeylRepresentative w
  have hm : (m : rationalPoints G)⁻¹ * m' ∈ centralizerPoints p.inclusion := by
    rw [p.centralizerPoints_eq_range, ← hm']
    have hfactor : (m : rationalPoints G)⁻¹ * f m =
        (n⁻¹ * (m : rationalPoints G))⁻¹ * (n⁻¹ * f n) * f (n⁻¹ * m) := by
      rw [map_mul, map_inv]
      group
    rw [hfactor]
    exact (H₀).mul_mem ((H₀).mul_mem ((H₀).inv_mem ht) hz) hft
  have he : (QuotientGroup.mk m : relativeWeylGroup p.inclusion) = QuotientGroup.mk m' :=
    QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hm)
  have hperm : p.normalizerRootIndexPerm m = p.normalizerRootIndexPerm m' :=
    congrArg (p.isRootDatum.relativeRootEquiv.symm.permCongrHom.toMonoidHom.comp
      (relativeWeylRootPermutation p.inclusion)) he
  unfold m m' at hperm
  rw [normalizerRootIndexPerm_pinnedWeylRepresentative, normalizerRootIndexPerm_list_prod,
    θ.wordPerm_map_simpleIndex, wordPerm_reducedWord] at hperm
  refine ⟨_, ht, ?_⟩
  rw [mul_inv_cancel_left]
  exact θ.pinnedWeylRepresentative_map w hperm.symm

end Pinned

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}

local notation "Ω" => AlgebraicClosure F
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))

/-- Transport the pair along a twisted conjugacy. The action on its two
subgroups is ordinary conjugation. -/
theorem transport_pair {q r y : Geom L.group} (hy : (geomChart L.twist).conj y q = r)
    (P : L.PreservedPair q) : ∃ Q : L.PreservedPair r, SubgroupFunctor.range Q.t =
      ((geomEquiv L.group).symm y)⁻¹ • SubgroupFunctor.range P.t := by
  let E := (geomEquiv L.group).symm
  let x := (E y)⁻¹
  let e := (overClosure L.group).innerIso x
  have hxy : x * E q = E r * (x ≫ L.twistClosure.hom.hom.hom) := by
    change y⁻¹ * q * geomAut L.twist y = r at hy
    have ha : E (geomAut L.twist y) = rationalPoints.map L.twistClosure.hom (E y) :=
      (geomEquiv L.group).symm_apply_apply _
    change (E y)⁻¹ * E q = E r * rationalPoints.map L.twistClosure.hom ((E y)⁻¹)
    rw [← hy, map_mul, map_mul, map_inv, ha, map_inv, mul_inv_cancel_right]
  have he : (L.actionAt q).hom ≫ e.hom = e.hom ≫ (L.actionAt r).hom := by
    change (L.twistClosure.hom ≫ ((overClosure L.group).innerIso (E q)).hom) ≫
      ((overClosure L.group).innerIso x).hom = ((overClosure L.group).innerIso x).hom ≫
        L.twistClosure.hom ≫ ((overClosure L.group).innerIso (E r)).hom
    rw [Category.assoc, ← innerIso_mul_hom, ← Category.assoc ((overClosure L.group).innerIso x).hom,
      innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom, hxy]
  have aux {H : GroupScheme (Spec (CommRingCat.of Ω))} (i : H ⟶ overClosure L.group)
      (hi : SubgroupFunctor.range (i ≫ (L.actionAt q).hom) = SubgroupFunctor.range i) :
      SubgroupFunctor.range ((i ≫ e.hom) ≫ (L.actionAt r).hom) = SubgroupFunctor.range (i ≫ e.hom) := by
    rw [Category.assoc, ← he, ← Category.assoc]
    exact SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi
  refine ⟨⟨P.borel, P.torus, P.b ≫ e.hom, P.t ≫ e.hom, ?_, aux P.b P.preservesBorel,
    aux P.t P.preservesTorus⟩, (SubgroupFunctor.basePoint_smul_range P.t x).symm⟩
  obtain ⟨hb, ht, i, hi⟩ := P.pair
  exact ⟨hb.comp_iso e, ht.comp_iso e, i, by rw [← Category.assoc, hi]⟩

/-- Conjugate a preserved torus to the prescribed admissible torus by an
element of the stable centralizer. -/
theorem align [CharZero F] {r : Geom L.group} (P : L.PreservedPair r) (hr : r ∈ S.incl.range) :
    ∃ d ∈ L.I r, ∀ z : Geom L.group,
      (geomEquiv L.group).symm z ∈ (SubgroupFunctor.range P.t).carrier pt ↔
        d * z * d⁻¹ ∈ S.incl.range := by
  obtain ⟨Q, hQ⟩ := S.exists_preserved_pair hr
  let C := full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm r)
  obtain ⟨d, hd, he⟩ := conjugate_tori L.reductiveClosure P.pair Q.pair (L.actionAt r)
    P.preservesBorel P.preservesTorus Q.preservesBorel Q.preservesTorus C.hom C.closed C.represents.2
  have hi := (stableCentralizer L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm r)).2.2.2.2.2.1 hd
  refine ⟨geomEquiv L.group d, ⟨d, hi, rfl⟩, fun z => ?_⟩
  rw [← mem_closure_iff S, hQ, ← he, SubgroupFunctor.mem_basePoint_smul, constantPoint_self,
    map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Correct the given twisted conjugator on the right. -/
theorem align_conjugate [CharZero F] {q r y : Geom L.group} (hq : q ∈ T.incl.range)
    (hr : r ∈ S.incl.range) (hy : (geomChart L.twist).conj y q = r) :
    ∃ g ∈ L.I r, ∀ z, z ∈ T.incl.range ↔ (y * g)⁻¹ * z * (y * g) ∈ S.incl.range := by
  obtain ⟨P, hP⟩ := T.exists_preserved_pair hq
  obtain ⟨Q, hQ⟩ := transport_pair hy P
  obtain ⟨d, hd, h⟩ := align (S := S) Q hr
  refine ⟨d⁻¹, (L.I r).inv_mem hd, fun z => ?_⟩
  have h' := h (y⁻¹ * z * y)
  rw [hQ, SubgroupFunctor.mem_basePoint_smul, constantPoint_self, inv_inv, map_mul, map_mul,
    map_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, ← hP, mem_closure_iff T] at h'
  rw [h', mul_inv_rev, inv_inv]
  simp only [mul_assoc]

/-- A twist-equivariant isomorphism of the full tori descends to the two
coinvariant groups of geometric points. -/
theorem descend (hT : T.Geometric) (hS : S.Geometric) (e : T.Points ≃* S.Points)
    (he : ∀ a, e (T.twist a) = S.twist (e a)) :
    ∃ w : T.Target ≃* S.Target, ∀ a, w (T.conorm a) = S.conorm (e a) := by
  have hk : T.conorm.ker.map e.toMonoidHom = S.conorm.ker := by
    apply Subgroup.ext
    intro b
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t, rfl⟩ := (T.conorm_one_iff hT a).mp ha
      apply (S.conorm_one_iff hS _).mpr
      refine ⟨e t, ?_⟩
      change e (t * (T.twist t)⁻¹) = _
      rw [map_mul, map_inv, he]
    · intro hb
      obtain ⟨s, rfl⟩ := (S.conorm_one_iff hS b).mp hb
      obtain ⟨t, rfl⟩ := e.surjective s
      refine ⟨_, (T.conorm_one_iff hT _).mpr ⟨t, rfl⟩, ?_⟩
      change e (t * (T.twist t)⁻¹) = _
      rw [map_mul, map_inv, he]
  let v := QuotientGroup.congr _ _ e hk
  refine ⟨(T.conormEquiv hT).symm.trans (v.trans (S.conormEquiv hS)), fun a => ?_⟩
  change S.conormEquiv hS (v ((T.conormEquiv hT).symm
    (T.conormEquiv hT (QuotientGroup.mk a)))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem intertwines {M : Type*} [Group M] (α : M ≃* M) (x q r a b : M)
    (hx : x * q = r * α x) (ha : q * α a = α a * q) (hb : r * α b = α b * r)
    (he : x * a * x⁻¹ = b) : x * α a * x⁻¹ = α b := by
  have he' : α x * α a = α b * α x := by
    rw [← he, map_mul, map_mul, map_inv, inv_mul_cancel_right]
  rw [mul_inv_eq_iff_eq_mul]
  apply mul_right_cancel (b := q)
  calc
    x * α a * q = x * q * α a := by rw [mul_assoc, ← ha, mul_assoc]
    _ = r * (α x * α a) := by rw [hx, mul_assoc]
    _ = α b * (x * q) := by rw [he', ← mul_assoc, hb, mul_assoc, hx]
    _ = α b * x * q := (mul_assoc _ _ _).symm

/-- The ordinary conjugation between two tori is compatible with the twists
when the inverse conjugator takes the first marked point to the second. -/
theorem carries (hT : T.Geometric) (hS : S.Geometric) {q r x : Geom L.group}
    (hq : q ∈ T.incl.range) (hr : r ∈ S.incl.range) (hx : x * q = r * geomAut L.twist x)
    (hc : ∀ z, z ∈ T.incl.range ↔ x * z * x⁻¹ ∈ S.incl.range) :
    ∃ w, T.Carries S x w := by
  let c := MulAut.conj x
  have hmap : T.incl.range.map c.toMonoidHom = S.incl.range := by
    apply Subgroup.ext
    intro z
    obtain ⟨z, rfl⟩ := c.surjective z
    exact (Subgroup.mem_map_iff_mem (f := c.toMonoidHom) c.injective).trans (hc z)
  let e := (MonoidHom.ofInjective hT.1).trans ((c.subgroupMap T.incl.range).trans
    ((MulEquiv.subgroupCongr hmap).trans (MonoidHom.ofInjective hS.1).symm))
  have he (a : T.Points) : x * T.incl a * x⁻¹ = S.incl (e a) := by
    simp only [e, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]
    rfl
  have he' (a : T.Points) : e (T.twist a) = S.twist (e a) := by
    apply hS.1
    rw [← he, hT.2.2.1, hS.2.2.1]
    refine intertwines _ _ _ _ _ _ hx ?_ ?_ (he a)
    · obtain ⟨t, rfl⟩ := hq
      rw [← hT.2.2.1, ← map_mul, ← map_mul, mul_comm]
    · obtain ⟨s, rfl⟩ := hr
      rw [← hS.2.2.1, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨w, hw⟩ := descend hT hS e he'
  refine ⟨w, fun a => ⟨e a, he a, ?_, hw a⟩, fun b => ?_⟩
  · rw [he, he']
  · obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [← he]; group
    · rw [← he', ← he]; group
    · rw [← hw, MulEquiv.symm_apply_apply]

theorem carries_conjugate [CharZero F] (hT : T.Geometric) (hS : S.Geometric)
    (q r y : Geom L.group) (hq : q ∈ T.incl.range) (hr : r ∈ S.incl.range)
    (hy : (geomChart L.twist).conj y q = r) :
    ∃ g ∈ L.I r, ∃ w, T.Carries S (y * g)⁻¹ w := by
  obtain ⟨g, hg, h⟩ := align_conjugate (T := T) (S := S) hq hr hy
  refine ⟨g, hg, carries hT hS hq hr ?_ ?_⟩
  · have h' : (geomChart L.twist).conj (y * g) q = r := by
      rw [TwistedSpace.conj_mul, hy, fixed_of_mem_I hg]
    change (y * g)⁻¹ * q * geomAut L.twist (y * g) = r at h'
    rw [map_inv, ← h', mul_inv_cancel_right]
  · rw [inv_inv]; exact h

/-- Intertwining on the torus means that the discrepancy between `x` and
its twist centralizes the source torus. -/
theorem discrepancy (hT : T.Geometric) (hS : S.Geometric) {x : Geom L.group}
    {w : T.Target ≃* S.Target} (h : T.Carries S x w) :
    ∀ t ∈ T.incl.range, t * (x⁻¹ * geomAut L.twist x) = (x⁻¹ * geomAut L.twist x) * t := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := T.twist.surjective a
  obtain ⟨b, ha, hb, -⟩ := h.1 a
  have he := congrArg (geomAut L.twist) ha
  rw [map_mul, map_mul, map_inv, ← hT.2.2.1, ← hS.2.2.1, ← hb] at he
  calc
    _ = x⁻¹ * (x * T.incl (T.twist a) * x⁻¹) * geomAut L.twist x := by group
    _ = _ := by rw [← he]; group

/-- Move a transporter to one reference subgroup, correct it there, and
move the correction back to the target subgroup. -/
private theorem correct {M K : Type*} [Group M] [Group K] (E : K ≃* M)
    (α : M ≃* M) (β : K →* K) (hβ : ∀ a, E (β a) = α (E a))
    (H : Subgroup K) (A B : Subgroup M) (d e x : M) (hd : α d = d) (he : α e = e)
    (hA : ∀ z, E.symm z ∈ H ↔ d * z * d⁻¹ ∈ A)
    (hB : ∀ z, E.symm z ∈ H ↔ e * z * e⁻¹ ∈ B)
    (hx : ∀ z, z ∈ A ↔ x * z * x⁻¹ ∈ B)
    (hc : ∀ z ∈ A, z * (x⁻¹ * α x) = (x⁻¹ * α x) * z)
    (hlift : ∀ n : K, (∀ t, t ∈ H ↔ n * t * n⁻¹ ∈ H) →
      (∀ t ∈ H, t * (n⁻¹ * β n) = (n⁻¹ * β n) * t) → ∃ t ∈ H, β (n * t) = n * t) :
    ∃ b ∈ B, α (b * x) = b * x := by
  let n := E.symm (e⁻¹ * x * d)
  have hn : E n = e⁻¹ * x * d := E.apply_symm_apply _
  have ha (t : K) : t ∈ H ↔ d * E t * d⁻¹ ∈ A := by
    rw [← hA, MulEquiv.symm_apply_apply]
  have hb (t : K) : t ∈ H ↔ e * E t * e⁻¹ ∈ B := by
    rw [← hB, MulEquiv.symm_apply_apply]
  have hnorm (t : K) : t ∈ H ↔ n * t * n⁻¹ ∈ H := by
    rw [ha t, hx, hb, map_mul, map_mul, map_inv, hn]
    rw [show e * (e⁻¹ * x * d * E t * (e⁻¹ * x * d)⁻¹) * e⁻¹ =
      x * (d * E t * d⁻¹) * x⁻¹ by group]
  have hcent (t : K) (ht : t ∈ H) : t * (n⁻¹ * β n) = (n⁻¹ * β n) * t := by
    have hδ : E (n⁻¹ * β n) = d⁻¹ * (x⁻¹ * α x) * d := by
      rw [map_mul, map_inv, hβ, hn, map_mul, map_mul, map_inv, hd, he]
      group
    apply E.injective
    rw [map_mul, map_mul E (n⁻¹ * β n), hδ]
    calc
      _ = d⁻¹ * (d * E t * d⁻¹ * (x⁻¹ * α x)) * d := by group
      _ = _ := by rw [hc _ ((ha t).mp ht)]; group
  obtain ⟨t, ht, hft⟩ := hlift n hnorm hcent
  refine ⟨_, (hx _).mp ((ha t).mp ht), ?_⟩
  have hfix : α (E (n * t)) = E (n * t) := by rw [← hβ, hft]
  have heq : x * (d * E t * d⁻¹) * x⁻¹ * x = e * E (n * t) * d⁻¹ := by
    rw [map_mul, hn]; group
  rw [heq, map_mul, map_mul, map_inv, hd, he, hfix]

/-- Both admissible tori can be compared with the pinned torus by fixed
conjugators. In pinned coordinates the desired lift is a Tits representative. -/
theorem fixed_transporter [CharZero F] (hT : T.Geometric) (hS : S.Geometric)
    (x : Geom L.group) (w : T.Target ≃* S.Target) (h : T.Carries S x w) :
    ∃ b : S.Points, geomAut L.twist (S.incl b * x) = S.incl b * x := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨D, θ, hθ⟩ := L.preservesSplitting
  let p := D.pinning
  have he : θ.groupIso = L.twistClosure := hθ
  have hact : (L.actionAt 1).hom = θ.groupIso.hom := by
    rw [he, QuasiSplitChart.actionAt, adjointAt, map_one, Iso.trans_hom, innerIso_one_hom,
      Category.comp_id]
  let P : L.PreservedPair 1 :=
    ⟨p.negativeBorel, p.torus, p.negativeBorelHom, p.inclusion, p.isBorelPair_negativeBorelHom,
      by rw [hact]; exact θ.range_negativeBorelHom_comp,
      by rw [hact, θ.square]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso θ.torusIso) _⟩
  obtain ⟨d, hd, hA⟩ := align (S := T) P T.incl.range.one_mem
  obtain ⟨e, he', hB⟩ := align (S := S) P S.incl.range.one_mem
  have fixed {z : Geom L.group} (hz : z ∈ L.I 1) : geomAut L.twist z = z := by
    have hz' := fixed_of_mem_I hz
    change z⁻¹ * 1 * geomAut L.twist z = 1 at hz'
    rw [mul_one, inv_mul_eq_one] at hz'
    exact hz'.symm
  have hβ (a : rationalPoints (overClosure L.group)) :
      geomEquiv L.group (rationalPoints.map θ.groupIso.hom a) =
        geomAut L.twist (geomEquiv L.group a) := by
    rw [he]
    change _ = geomEquiv L.group (rationalPoints.map L.twistClosure.hom
      ((geomEquiv L.group).symm (geomEquiv L.group a)))
    rw [MulEquiv.symm_apply_apply]
  have hx (z : Geom L.group) : z ∈ T.incl.range ↔ x * z * x⁻¹ ∈ S.incl.range := by
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb, -⟩ := h.1 a
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha, -⟩ := h.2 b
      refine ⟨a, ?_⟩
      rw [← ha, hb]; group
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := correct (geomEquiv L.group) (geomAut L.twist)
    (rationalPoints.map θ.groupIso.hom) hβ ((SubgroupFunctor.range p.inclusion).carrier pt)
    T.incl.range S.incl.range d e x (fixed hd) (fixed he') hA hB hx (discrepancy hT hS h)
    (fixed_representative p θ)
  exact ⟨b, hb⟩

end AmbientTori

/-- Conjugacy through the stable centralizer and fixed representatives for
transporters between admissible tori. -/
theorem ambientTori : AmbientToriStatement.{u} := by
  intro F _ _ L T S hT hS
  exact ⟨AmbientTori.carries_conjugate hT hS, AmbientTori.fixed_transporter hT hS⟩

end Langlands.Stabilization.TwistedElliptic
