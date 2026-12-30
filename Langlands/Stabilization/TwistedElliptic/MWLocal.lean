import Langlands.Stabilization.TwistedElliptic.MWFrame

/-! # The local Weyl action on the induced Borels -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.MW.Local
open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer Neutral
open Endoscopy.Weighted.DiagramPinnedNormalizerProof Endoscopy.Weighted.DiagramRegularWeylProof
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F} {A : Frame L}
  {q r n : Geom L.group} {w : MulAut A.T.Target}
local notation "K" => AlgebraicClosure F
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "E" => geomEquiv L.group

/-- A torus normalizer in the connected centralizer commutes with the twist on the
torus and thus acts on its coinvariants. -/
theorem carries (hq : q ∈ A.T.incl.range) (hn : n ∈ L.connectedPoints q)
    (h : ∀ x, x ∈ A.T.incl.range ↔ n * x * n⁻¹ ∈ A.T.incl.range) :
    ∃ v, A.T.Carries A.T n v := by
  let T := A.T
  have h1 (x : T.Points) : n * T.incl x * n⁻¹ ∈ T.incl.range := (h _).mp ⟨x, rfl⟩
  have h2 (x : T.Points) : n⁻¹ * T.incl x * n ∈ T.incl.range := by
    apply (h _).mpr
    rw [show n * (n⁻¹ * T.incl x * n) * n⁻¹ = T.incl x by group]
    exact ⟨_, rfl⟩
  let f := conjAut A.geometric.1 n (fun x => MonoidHom.mem_range.mp (h1 x))
    (fun x => MonoidHom.mem_range.mp (h2 x))
  have hf (x : T.Points) : T.incl (f x) = n * T.incl x * n⁻¹ :=
    conjAut_apply A.geometric.1 n _ _ x
  have hc (x : T.Points) : f (T.twist x) = T.twist (f x) := by
    apply A.geometric.1
    have hθ := commutes hn
    have ht (y : T.Points) : q * T.incl y = T.incl y * q := by
      obtain ⟨a, ha⟩ := hq
      rw [← ha, ← map_mul, ← map_mul, mul_comm]
    have hθ' : geomAut L.twist n = q⁻¹ * n * q := by
      rw [mul_assoc, ← hθ, inv_mul_cancel_left]
    rw [T.incl_twist (f x), hf x, map_mul, map_mul, map_inv, ← T.incl_twist x, hθ']
    symm
    calc
      _ = q⁻¹ * (n * (q * T.incl (T.twist x) * q⁻¹) * n⁻¹) * q := by group
      _ = _ := by
        rw [ht, mul_inv_cancel_right, ← hf, mul_assoc, ← ht, inv_mul_cancel_left]
  have hker : T.conorm.ker.map f = T.conorm.ker := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := (T.conorm_one_iff A.geometric a).mp ha
      exact (T.conorm_one_iff A.geometric _).mpr ⟨f b, by change f _ = _; rw [map_mul, map_inv, hc]⟩
    · intro hx
      obtain ⟨b, rfl⟩ := (T.conorm_one_iff A.geometric x).mp hx
      refine ⟨f.symm b * (T.twist (f.symm b))⁻¹,
        (T.conorm_one_iff A.geometric _).mpr ⟨_, rfl⟩, ?_⟩
      change f _ = _
      rw [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
  let e := T.conormEquiv A.geometric
  let v := e.symm.trans ((QuotientGroup.congr _ _ f hker).trans e)
  have hv (x : T.Points) : v (T.conorm x) = T.conorm (f x) := by
    change e ((QuotientGroup.congr _ _ f hker) (e.symm (e (QuotientGroup.mk x)))) = _
    rw [MulEquiv.symm_apply_apply, QuotientGroup.congr_mk]
    rfl
  refine ⟨v, ⟨fun x => ⟨f x, (hf x).symm, ?_, hv x⟩, ?_⟩⟩
  · rw [← hf, hc]
  · intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [hf]; group; rfl
    · rw [← hc, hf]; group; rfl
    · rw [← hv, MulEquiv.symm_apply_apply]

omit [CharZero F] in
theorem mem_torus (A : Frame L) (x : rationalPoints (overClosure L.group)) :
    E x ∈ A.T.incl.range ↔ x ∈ (SubgroupFunctor.range A.P.t).carrier pt := by
  rw [A.torus]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (E).injective he ▸ hy
  · exact fun hx => ⟨_, hx, rfl⟩

omit [CharZero F] in
theorem normalizes (A : Frame L) (x : rationalPoints (overClosure L.group)) :
    x ∈ normalizerPoints A.P.t ↔
      ∀ y, y ∈ A.T.incl.range ↔ E x * y * (E x)⁻¹ ∈ A.T.incl.range := by
  have ht := A.P.pair.2.1
  have : IsClosedImmersion A.P.t.hom.hom.left := ht.2.1
  have : Smooth A.P.torus.toGrp.X.hom := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed.smooth
  have : IsReduced A.P.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ A.P.torus.toGrp.X.hom
  rw [← torusNormalizer_carrier_base, torusNormalizer,
    SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points ht.2.1,
    Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := (E).surjective y
    rw [← map_inv, ← map_mul, ← map_mul, mem_torus, mem_torus]
    exact h z
  · intro h y
    rw [← mem_torus A, ← mem_torus A, map_mul, map_mul, map_inv]
    exact h _

abbrev incl (L : QuasiSplitChart F) (q : Geom L.group) :=
  identityComponentι (C L q).group ≫ (C L q).hom

theorem closed (L : QuasiSplitChart F) (q : Geom L.group) : IsClosedSubgroup (incl L q) :=
  (IdentityComponent.isClosedSubgroup_identityComponentι _).comp (C L q).closed

theorem in_connected {x : rationalPoints (overClosure L.group)} :
    E x ∈ L.connectedPoints q ↔ x ∈ (SubgroupFunctor.range (incl L q)).carrier pt := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (E).injective he ▸ hy
  · exact fun hx => ⟨_, hx, rfl⟩

omit [CharZero F] in
private theorem preserves_of_mem {H : GroupScheme S} (i : H ⟶ overClosure L.group)
    (hi : SubgroupFunctor.range (i ≫ (L.actionAt 1).hom) = SubgroupFunctor.range i)
    (hq : (E).symm q ∈ (SubgroupFunctor.range i).carrier pt) :
    SubgroupFunctor.range (i ≫ (L.actionAt q).hom) = SubgroupFunctor.range i := by
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one,
    innerIso_one_hom, Category.comp_id] at hi
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hq
  rw [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi, ← ha, range_comp_innerIso_of_mem]

/-- The given ambient Borel is dynamic for a direction of the neutral group. -/
theorem direction [IsAffineHom (overClosure L.group).X.hom] (hq : q ∈ A.T.incl.range) :
    IsConnectedReductive (identityComponent (C L q).group) ∧
    ∃ (ν : cocharacterLattice A.P.torus)
      (χ : (Gm S).toGrp ⟶ identityComponent (C L q).group),
      IsRegularCocharacter A.P.t ν ∧ χ ≫ incl L q = CommGroupScheme.groupHom ν ≫ A.P.t ∧
      SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.P.t) := by
  have hq' : E ((E).symm q) ∈ A.T.incl.range := by rwa [MulEquiv.apply_symm_apply]
  have hb := preserves_of_mem (L := L) A.P.b A.P.preservesBorel
    ((Splitting.borel_mem _ _).mp (A.torus_le_borel hq'))
  have ht := preserves_of_mem (L := L) A.P.t A.P.preservesTorus ((mem_torus A _).mp hq')
  have := L.reductiveClosure.smooth
  refine ⟨fixedNeutralReductive L.reductiveClosure A.P.t A.P.pair.2.1 (L.actionAt q) ht
    (C L q).hom (C L q).represents, ?_⟩
  obtain ⟨ν, hr, hf, he⟩ := DynamicBorel.fixed_direction L.reductiveClosure (L.actionAt q)
    A.P.b A.P.t A.P.pair hb ht
  have := (C L q).closed.mono_overHom
  have : ConnectedSpace (Gm S).toGrp.X.left := isSplitTorus_gm.connectedSpace
  obtain ⟨f, h⟩ := EndoscopicTorus.exists_lift_of_range_le (C L q).hom
    (CommGroupScheme.groupHom ν ≫ A.P.t) (by
      rw [(C L q).represents.2]
      intro U a ha
      obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp ha
      rw [mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom]
      change w ≫ ((CommGroupScheme.groupHom ν ≫ A.P.t) ≫ (L.actionAt q).hom).hom.hom = _
      rw [hf])
  refine ⟨ν, IdentityComponent.factor _ f, hr, ?_, he⟩
  rw [incl, IdentityComponent.factor_identityComponentι_assoc, h]

/-- A direction transported from the source lies in the neutral target, by density
of the points of the multiplicative group. -/
private theorem transport_direction (u : rationalPoints (overClosure L.group))
    (hi : Frame.Identifies L (E u) q r)
    (χ : (Gm S).toGrp ⟶ identityComponent (C L q).group) :
    ∃ ψ : (Gm S).toGrp ⟶ identityComponent (C L r).group,
      ψ ≫ incl L r = (χ ≫ incl L q) ≫ ((overClosure L.group).innerIso u).hom := by
  have : Smooth (Gm S).toGrp.X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm S).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ (Gm S).toGrp.X.hom
  have := (closed L r).mono_overHom
  apply EndoscopicTorus.exists_lift_of_range_le
  apply SubgroupFunctor.range_le_of_algClosed_points (closed L r)
  intro y hy
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    ← in_connected, map_mul, map_mul, map_inv, hi, in_connected]
  exact SubgroupFunctor.range_comp_le χ (incl L q) _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)

private theorem induced_mem [IsAffineHom (overClosure L.group).X.hom]
    [IsAffineHom (identityComponent (C L q).group).X.hom]
    (χ : (Gm S).toGrp ⟶ identityComponent (C L q).group)
    (he : SubgroupFunctor.range A.P.b = Dynamic.parabolic (χ ≫ incl L q))
    (x : rationalPoints (identityComponent (C L q).group)) :
    x ∈ (Dynamic.parabolic χ).carrier pt ↔ E (rationalPoints.map (incl L q) x) ∈ borel A.P := by
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ _ (closed L q), ← he,
    SubgroupFunctor.mem_comap, Splitting.borel_mem, rationalPoints.map_apply]

/-- If an element of the connected centralizer normalizes the ambient torus and
preserves the induced Borel, then it lies in the ambient torus. -/
theorem rigid (hq : q ∈ A.T.incl.range) (hn : n ∈ L.connectedPoints q)
    (hw : A.T.Carries A.T n w) (hp : A.Preserves n q) : w = 1 := by
  have := L.reductiveClosure.isAffineHom
  obtain ⟨hJ, ν, χ, hν, hχ, hb⟩ := direction hq
  let J := identityComponent (C L q).group
  let i := incl L q
  have := hJ.isAffineHom
  have := hJ.smooth
  have := hJ.connectedSpace
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have := (closed L q).mono_overHom
  have hb' := DynamicBorel.restrict_borel L.reductiveClosure hJ A.P.t A.P.pair.2.1 i ν hν χ hχ
  have hmem (y : rationalPoints J) :
      y ∈ (SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ)).carrier pt ↔
        E (rationalPoints.map i y) ∈ borel A.P := by
    rw [(Dynamic.Affine.isRepresentedBy_parabolicHom χ).2]
    exact induced_mem χ (by rw [hχ]; exact hb) y
  obtain ⟨x, ⟨y, rfl⟩, rfl⟩ := hn
  have hy : y ∈ (SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ)).carrier pt := by
    rw [← borelNormalizer K J _ _ hb', Subgroup.mem_normalizer_iff]
    intro z
    rw [hmem, hmem, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    exact (hp _ ⟨_, ⟨z, rfl⟩, rfl⟩).symm
  have hm := (hmem y).mp hy
  rw [Splitting.borel_mem] at hm
  have ht : rationalPoints.map i y ∈ normalizerPoints A.P.t := (normalizes A _).mpr hw.normalizes
  have hc : rationalPoints.map i y ∈ centralizerPoints A.P.t := by
    obtain ⟨p, he⟩ := SubgroupFunctor.mem_range.mp hm
    rw [← he] at ht ⊢
    apply WeylBorel.normalizer_in_borel_centralizes A.P.pair.2.1 A.P.pair.1 _ p ht
    obtain ⟨f, hf⟩ := A.P.pair.2.2
    rw [← hf]
    exact SubgroupFunctor.range_comp_le _ _
  have hx := (mem_torusCentralizer_base_iff A.P.t _).mpr ((mem_centralizerPoints A.P.t).mp hc)
  rw [maximalTorusCentralizer K _ L.reductiveClosure _ _ A.P.pair.2.1] at hx
  exact hw.unique A.geometric A.geometric ((A.faithful.2 _).mpr ((mem_torus A _).mpr hx))

/-- A transporter of the two neutral groups is corrected by an element of the
target neutral group normalizing the torus. -/
theorem adjust (hq : q ∈ A.T.incl.range) (hr : r ∈ A.T.incl.range)
    (hw : A.T.Carries A.T n w) (hi : Frame.Identifies L n q r) :
    ∃ x ∈ L.connectedPoints r, ∃ v, A.T.Carries A.T x v ∧ A.Preserves (x * n) q := by
  have := L.reductiveClosure.isAffineHom
  obtain ⟨u, rfl⟩ := (E).surjective n
  obtain ⟨_, νs, ψ, hm, hp, hb⟩ := direction hq
  obtain ⟨hJ, ν, χ, hν, hχ, hc⟩ := direction hr
  let J := identityComponent (C L r).group
  let i := incl L r
  let G := overClosure L.group
  have := hJ.isAffineHom
  have := (closed L r).mono_overHom
  obtain ⟨f, hf⟩ := (normalizes A u).mpr hw.normalizes
  obtain ⟨φ, hφ⟩ := transport_direction u hi ψ
  rw [hp] at hφ
  have hφ' : φ ≫ i = CommGroupScheme.groupHom (νs ≫ f.hom) ≫ A.P.t := by
    rw [hφ, Category.assoc, show A.P.t ≫ (G.innerIso u).hom =
      CommGroupScheme.groupHom f.hom ≫ A.P.t from hf]
    rfl
  obtain ⟨a, ha, hd⟩ := DynamicBorel.compareBorels L.reductiveClosure hJ A.P.t A.P.pair.2.1 i ν _
    hν (regular_comp hf hm) χ φ hχ hφ'
  let x := rationalPoints.map i a⁻¹
  have hx : E x ∈ L.connectedPoints r := ⟨_, ⟨a⁻¹, rfl⟩, rfl⟩
  have hxN : x ∈ normalizerPoints A.P.t := by
    rw [show x = (rationalPoints.map i a)⁻¹ from map_inv _ _]
    exact (normalizerPoints A.P.t).inv_mem ha
  obtain ⟨v, hv⟩ := carries hr hx ((normalizes A _).mp hxN)
  refine ⟨E x, hx, v, hv, ?_⟩
  let y := x * u
  have he : (φ ≫ (J.innerIso a⁻¹).hom) ≫ i =
      (CommGroupScheme.groupHom νs ≫ A.P.t) ≫ (G.innerIso y).hom := by
    rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, hφ, Category.assoc,
      ← innerIso_mul_hom]
    rfl
  have hd' : (SubgroupFunctor.range A.P.b).comap i =
      ((SubgroupFunctor.range A.P.b).comap (G.innerIso y⁻¹).hom).comap i := by
    rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ _ (closed L r),
      Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ _ (closed L r),
      hχ, ← hc, he, ← smul_parabolic, ← hb] at hd
    exact hd
  intro g hg
  have hxy : E y = E x * E u := map_mul _ _ _
  have hk : E y * g * (E y)⁻¹ ∈ L.connectedPoints r := by
    rw [hxy, show E x * E u * g * (E x * E u)⁻¹ = E x * (E u * g * (E u)⁻¹) * (E x)⁻¹ by group]
    exact (L.connectedPoints r).mul_mem ((L.connectedPoints r).mul_mem hx ((hi g).mpr hg))
      ((L.connectedPoints r).inv_mem hx)
  obtain ⟨z, hz, hz'⟩ := hk
  obtain ⟨d, rfl⟩ := SubgroupFunctor.mem_range.mp (show z ∈ (SubgroupFunctor.range i).carrier pt from hz)
  change E (d ≫ i.hom.hom) = E y * g * (E y)⁻¹ at hz'
  rw [← hxy, ← hz', Splitting.borel_mem]
  change d ∈ ((SubgroupFunctor.range A.P.b).comap i).carrier pt ↔ _
  rw [hd', SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, comp_innerIso_hom,
    constantPoint_self, ← Splitting.borel_mem A.P, map_mul, map_mul, map_inv, map_inv, hz']
  rw [map_inv, show (E y)⁻¹ * (E y * g * (E y)⁻¹) * (E y)⁻¹⁻¹ = g by group]

theorem geometry (A : Frame L) : A.Geometry :=
  ⟨Neutral.conjugation, Neutral.galois, Neutral.fixed, adjust, rigid⟩

end Langlands.Stabilization.TwistedElliptic.MW.Local
