import Langlands.Stabilization.TwistedElliptic.MWChambers
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof

/-! # Transport of neutral twisted centralizers on geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.MW.Neutral
open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer
open GroupScheme.GaloisPointComparison GroupScheme.Descent.GaloisInvariantClosedSubgroup
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private theorem connected_map {X Y B : GroupScheme S}
    [IsReduced X.X.left] [LocallyOfFiniteType X.X.hom] [ConnectedSpace X.X.left]
    [Smooth B.X.hom] [IsAffineHom B.X.hom] {j : B ⟶ Y}
    (hj : IsClosedSubgroup j) (b : X ⟶ Y) (e : Y ≅ Y)
    (h : ∀ y ∈ (SubgroupFunctor.range b).carrier pt,
      rationalPoints.mapEquiv e y ∈ (SubgroupFunctor.range j).carrier pt)
    (x : rationalPoints Y) (hx : x ∈ (SubgroupFunctor.range b).carrier pt) :
    rationalPoints.mapEquiv e x ∈ neutralPoints j := by
  let f := b ≫ e.hom
  have hpts : (SubgroupFunctor.range f).carrier pt ≤ (SubgroupFunctor.range j).carrier pt := by
    intro z hz
    obtain ⟨d, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    rw [show f = b ≫ e.hom from rfl, Grp.comp_hom_hom, ← Category.assoc]
    exact h _ (SubgroupFunctor.mem_range.mpr ⟨d, rfl⟩)
  have hf := SubgroupFunctor.factorOfAlgClosedPoints_comp hj hpts
  have hle : SubgroupFunctor.range f ≤ SubgroupFunctor.range (identityComponentι B ≫ j) := by
    apply SubgroupFunctor.range_le_of_factor
      (IdentityComponent.factor B (SubgroupFunctor.factorOfAlgClosedPoints hj hpts))
    rw [IdentityComponent.factor_identityComponentι_assoc, hf]
  obtain ⟨d, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  apply hle pt
  refine SubgroupFunctor.mem_range.mpr ⟨d, ?_⟩
  rw [show f = b ≫ e.hom from rfl, Grp.comp_hom_hom, ← Category.assoc]
  rfl

/-- A semilinear group isomorphism taking the neutral component into a closed
subgroup on points takes it into the neutral component there. -/
theorem neutral_map {C B : GroupScheme S} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    [Smooth B.X.hom] [IsAffineHom B.X.hom] {i : C ⟶ overClosure G} {j : B ⟶ overClosure G}
    (hj : IsClosedSubgroup j) (σ : Gal F) (e : overClosure G ≅ overClosure G)
    (h : ∀ x ∈ neutralPoints i, rationalPoints.mapEquiv e (rationalConjugate F K G σ x) ∈
      (SubgroupFunctor.range j).carrier pt) (x : rationalPoints (overClosure G))
    (hx : x ∈ neutralPoints i) :
    rationalPoints.mapEquiv e (rationalConjugate F K G σ x) ∈ neutralPoints j := by
  let a := identityComponentι C ≫ i
  let b := radicalGaloisHom a σ
  have : IsReduced (identityComponent C).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K
      (identityComponent C).X.left (identityComponent C).X.hom
  have : ConnectedSpace
      ((GroupScheme.baseChange (galoisBaseMap F K σ)).obj (identityComponent C)).X.left :=
    connectedSpace_baseChange_of_isIso _ _
  have hmem (y : rationalPoints (overClosure G)) :
      rationalConjugate F K G σ y ∈ (SubgroupFunctor.range b).carrier pt ↔ y ∈ neutralPoints i := by
    change _ ∈ (SubgroupFunctor.range (radicalGaloisHom a σ)).carrier pt ↔ _
    rw [← galoisTransport_range_eq]
    exact rationalConjugate_mem_galoisTransport_iff F K G σ (SubgroupFunctor.range a) y
  refine connected_map hj b e ?_ _ ((hmem x).mpr hx)
  intro z hz
  obtain ⟨y, rfl⟩ := (rationalConjugate F K G σ).surjective z
  exact h y ((hmem y).mp hz)

variable [CharZero F] {L : QuasiSplitChart F} {q r n z : Geom L.group}

abbrev C (L : QuasiSplitChart F) (q : Geom L.group) :=
  full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)

omit [CharZero F] in
theorem full_iff (L : QuasiSplitChart F) (q : Geom L.group) (x : rationalPoints (overClosure L.group)) :
    x ∈ (SubgroupFunctor.range (C L q).hom).carrier pt ↔
      q * geomAut L.twist (geomEquiv L.group x) = geomEquiv L.group x * q := by
  rw [StableIndexCount.mem_full_iff, constantPoint_self, mul_inv_eq_iff_eq_mul]
  rw [← (geomEquiv L.group).injective.eq_iff, map_mul, map_mul, MulEquiv.apply_symm_apply]
  simp only [geomAut, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

theorem commutes (hx : n ∈ L.connectedPoints q) : q * geomAut L.twist n = n * q := by
  obtain ⟨x, hx, rfl⟩ := hx
  apply (full_iff L q x).mp
  exact SubgroupFunctor.range_le_of_factor (identityComponentι (C L q).group) rfl _ hx

theorem fixed (hx : n ∈ L.connectedPoints q) : (geomChart L.twist).conj n⁻¹ q = q := by
  change n⁻¹⁻¹ * q * geomAut L.twist n⁻¹ = q
  rw [inv_inv, map_inv, ← commutes hx, mul_inv_cancel_right]

private theorem transfer (σ : Gal F) (n : Geom L.group)
    (h : ∀ x ∈ L.connectedPoints q,
      r * geomAut L.twist (n * (σ • x) * n⁻¹) = n * (σ • x) * n⁻¹ * r)
    {g : Geom L.group} (hg : g ∈ L.connectedPoints q) :
    n * (σ • g) * n⁻¹ ∈ L.connectedPoints r := by
  let e := (overClosure L.group).innerIso ((geomEquiv L.group).symm n)
  let a := rationalConjugate F K L.group σ
  have he (x : rationalPoints (overClosure L.group)) :
      geomEquiv L.group (rationalPoints.mapEquiv e (a x)) =
        n * (σ • geomEquiv L.group x) * n⁻¹ := by
    have hm : geomEquiv L.group (a x) = σ • geomEquiv L.group x :=
      baseChangeCoeffEquiv_rationalConjugate _ _ _ _ _
    rw [← hm, ← InnerFormTransport.geomIso_innerIso]
    simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, e]
  obtain ⟨x, hx, rfl⟩ := hg
  refine ⟨_, neutral_map (i := (C L q).hom) (C L r).closed σ e ?_ x hx, he x⟩
  intro y hy
  rw [full_iff, he]
  exact h _ ⟨y, hy, rfl⟩

theorem galois (σ : Gal F) (q g : Geom L.group) :
    σ • g ∈ L.connectedPoints (σ • q) ↔ g ∈ L.connectedPoints q := by
  have aux (τ : Gal F) (u x : Geom L.group) (hx : x ∈ L.connectedPoints u) :
      τ • x ∈ L.connectedPoints (τ • u) := by
    suffices 1 * (τ • x) * (1 : Geom L.group)⁻¹ ∈ L.connectedPoints (τ • u) by simpa
    refine transfer τ 1 ?_ hx
    intro y hy
    simpa only [one_mul, inv_one, mul_one, smul_mul', InnerFormTransport.smul_geomAut] using
      congrArg (fun v => τ • v) (commutes hy)
  exact ⟨fun h => by simpa using aux σ⁻¹ _ _ h, aux σ q g⟩

theorem conjugation (hz : IsCentralPoint z) (he : (geomChart L.twist).conj n⁻¹ q = z * r) :
    Frame.Identifies L n q r := by
  change n⁻¹⁻¹ * q * geomAut L.twist n⁻¹ = z * r at he
  rw [inv_inv, map_inv] at he
  have hn : r = z⁻¹ * (n * q * (geomAut L.twist n)⁻¹) := by rw [he, inv_mul_cancel_left]
  have test (g : Geom L.group) : r * geomAut L.twist (n * g * n⁻¹) = n * g * n⁻¹ * r ↔
      q * geomAut L.twist g = g * q := by
    have hc := (InnerFormTransport.commute_of_isCentralPoint hz (n * g * n⁻¹)).inv_left
    rw [hn, map_mul, map_mul, map_inv, ← mul_assoc (n * g * n⁻¹), ← hc.eq]
    constructor
    · intro h
      have e := congrArg (fun x => n⁻¹ * z * x * geomAut L.twist n) h
      group at e
      exact e
    · intro h
      have e := congrArg (fun x => z⁻¹ * n * x * (geomAut L.twist n)⁻¹) h
      convert e using 1 <;> group
  intro g
  constructor
  · intro hg
    have hk : n⁻¹ * ((1 : Gal F) • (n * g * n⁻¹)) * n⁻¹⁻¹ ∈ L.connectedPoints q := by
      refine transfer 1 n⁻¹ ?_ hg
      intro y hy
      apply (test _).mp
      rw [one_smul, show n * (n⁻¹ * y * n⁻¹⁻¹) * n⁻¹ = y by group]
      exact commutes hy
    rw [one_smul, show n⁻¹ * (n * g * n⁻¹) * n⁻¹⁻¹ = g by group] at hk
    exact hk
  · intro hg
    have hk : n * ((1 : Gal F) • g) * n⁻¹ ∈ L.connectedPoints r := by
      refine transfer 1 n ?_ hg
      intro y hy
      rw [one_smul, test]
      exact commutes hy
    simpa using hk

end Langlands.Stabilization.TwistedElliptic.MW.Neutral
