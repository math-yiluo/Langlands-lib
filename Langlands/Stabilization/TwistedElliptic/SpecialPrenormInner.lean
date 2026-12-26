import Langlands.Stabilization.TwistedElliptic.RegularPrenorm
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps
import Langlands.Stabilization.TwistedElliptic.PrenormTransport
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleSubproductGalois
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof

/-! # The stable centralizer at a special prenorm

Labesse, *Stable twisted trace formula: elliptic terms*, III.4.2–3 and the
inner-form half of III.4.9. For a special `L`-pair which is a prenorm of
`p θ`, the transported isomorphism `Int(x) ψ` carries the geometric stable
centralizer of `p θ` onto `I_q`, with Galois discrepancy given by
conjugation by points of `I_q`, and `I_q` descends to a closed subgroup of
the quasi-split group over the ground field. No regularity is assumed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer GroupScheme.GaloisPointComparison

universe u

namespace SpecialPrenormInner

/-! ### Group theory -/

section Group

variable {M : Type*} [Group M]

/-- If conjugation by `a` agrees on `I` with conjugation by a point of `I`,
then `a⁻¹` normalizes `I`. -/
theorem inv_conj_mem {I : Subgroup M} {a c : M} (hc : c ∈ I)
    (h : ∀ t ∈ I, a * t * a⁻¹ = c * t * c⁻¹) {w : M} (hw : w ∈ I) : a⁻¹ * w * a ∈ I := by
  have hw' : c⁻¹ * w * c ∈ I := I.mul_mem (I.mul_mem (I.inv_mem hc) hw) hc
  have h2 : a * (c⁻¹ * w * c) * a⁻¹ = w := by rw [h _ hw']; group
  have h3 : a⁻¹ * w * a = c⁻¹ * w * c :=
    calc a⁻¹ * w * a = a⁻¹ * (a * (c⁻¹ * w * c) * a⁻¹) * a := by rw [h2]
      _ = c⁻¹ * w * c := by group
  rw [h3]
  exact hw'

/-- A locally constant choice of inner representatives. -/
theorem exists_inner_cochain {Γ : Type*} [TopologicalSpace Γ] {I : Subgroup M} {a : Γ → M}
    (ha : IsLocallyConstant a)
    (h : ∀ σ, ∃ c ∈ I, ∀ t ∈ I, a σ * t * (a σ)⁻¹ = c * t * c⁻¹) :
    ∃ c : Γ → M, IsLocallyConstant c ∧ (∀ σ, c σ ∈ I) ∧
      ∀ σ, ∀ t ∈ I, a σ * t * (a σ)⁻¹ = c σ * t * (c σ)⁻¹ := by
  classical
  have h' : ∀ v : M, ∃ c ∈ I, (∃ σ, a σ = v) → ∀ t ∈ I, v * t * v⁻¹ = c * t * c⁻¹ := by
    intro v
    by_cases hv : ∃ σ, a σ = v
    · obtain ⟨σ, rfl⟩ := hv
      obtain ⟨c, hc, hct⟩ := h σ
      exact ⟨c, hc, fun _ => hct⟩
    · exact ⟨1, I.one_mem, fun h => absurd h hv⟩
  choose f hf hft using h'
  exact ⟨f ∘ a, ha.comp f, fun σ => hf _, fun σ => hft _ ⟨σ, rfl⟩⟩

end Group

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))

/-- The transported isomorphism `Int(x) ψ` over the algebraic closure. -/
abbrev transport (D : TwistedInnerForm θ L) (x : Geom L.group) :
    overClosure G ≅ overClosure L.group :=
  D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm x)

/-- On geometric points the transported isomorphism is `t ↦ x ψ(t) x⁻¹`. -/
theorem geomIso_transport (D : TwistedInnerForm θ L) (x : Geom L.group) (t : Geom G) :
    geomIso (transport D x) t = x * geomIso D.groupIso t * x⁻¹ := by
  have h : ∀ y : rationalPoints (overClosure G),
      rationalPoints.mapEquiv (transport D x) y =
        (geomEquiv L.group).symm x * rationalPoints.mapEquiv D.groupIso y *
          ((geomEquiv L.group).symm x)⁻¹ := by
    intro y
    rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, Iso.trans_hom,
      Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    rfl
  simp only [geomIso, MulEquiv.trans_apply, h, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- The Galois discrepancy of the transported isomorphism is the translated cochain. -/
theorem geomIso_transport_smul (D : TwistedInnerForm θ L) (x : Geom L.group) (σ : Gal F)
    (t : Geom G) :
    geomIso (transport D x) (σ • t) =
      D.translatedCochain x σ * (σ • geomIso (transport D x) t) *
        (D.translatedCochain x σ)⁻¹ := by
  rw [geomIso_transport, geomIso_transport, D.group_descent, TwistedInnerForm.translatedCochain,
    smul_mul', smul_mul', smul_inv']
  group

variable [CharZero F] (hG : IsConnectedReductive G) (p : rationalPoints G)

/-- The transported isomorphism carries the geometric stable centralizer onto `I_q`. -/
theorem mem_geomStable_iff_mem_I (D : TwistedInnerForm θ L) {x q : Geom L.group}
    (hq : D.translate x (geometricPoint p) = q) (t : Geom G) :
    t ∈ geomStable hG θ p ↔ geomIso (transport D x) t ∈ L.I q := by
  subst hq
  rw [geomIso_transport, TwistedInnerForm.translate, PrenormTransport.I_conj,
    PrenormTransport.I_phi hG p D]
  simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-! ### Rational points of the two subgroups over the algebraic closure -/

omit [CharZero F] in
theorem smooth_baseChange {S T : Scheme.{u}} (b : T ⟶ S) (H : GroupScheme S) [Smooth H.X.hom] :
    Smooth ((GroupScheme.baseChange b).obj H).X.hom := by
  change Smooth (Limits.pullback.snd H.X.hom b)
  infer_instance

/-- Rational points of the image of `L.stableInclusion q` are the points of `I_q`. -/
theorem mem_stableInclusion_iff (q : Geom L.group) (y : rationalPoints (overClosure L.group)) :
    y ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier pt ↔
      geomEquiv L.group y ∈ L.I q := by
  rw [SubgroupFunctor.mem_range, QuasiSplitChart.I, Subgroup.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨y, MonoidHom.mem_range.mpr ⟨w, by rw [rationalPoints.map_apply]; exact hw⟩, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp hz
    have hzy' : z = y := (geomEquiv L.group).injective hzy
    exact ⟨w, by rw [← rationalPoints.map_apply, hw, hzy']⟩

theorem geomEquiv_comp_transport (D : TwistedInnerForm θ L) (x : Geom L.group)
    (w : rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj (stable hG θ p))) :
    geomEquiv L.group (w ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map
        (stableι hG θ p) ≫ (transport D x).hom).hom.hom) =
      geomIso (transport D x)
        (GaloisH1.onPoints (stableι hG θ p) (geomEquiv (stable hG θ p) w)) := by
  have h := baseChangeCoeffEquiv_map F (AlgebraicClosure F) (stableι hG θ p) w
  change geomEquiv G _ = GaloisH1.onPoints (stableι hG θ p) (geomEquiv _ w) at h
  rw [← h, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
    rationalPoints.mapEquiv_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

/-- Rational points of the transported stable centralizer. -/
theorem mem_transport_range_iff (D : TwistedInnerForm θ L) (x : Geom L.group)
    (y : rationalPoints (overClosure L.group)) :
    y ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map
        (stableι hG θ p) ≫ (transport D x).hom)).carrier pt ↔
      ∃ t ∈ geomStable hG θ p, geomIso (transport D x) t = geomEquiv L.group y := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (StableIndexCount.mem_geomStable_iff hG θ p _).mpr ⟨_, rfl⟩,
      (geomEquiv_comp_transport hG p D x w).symm⟩
  · rintro ⟨t, ht, hte⟩
    obtain ⟨s, rfl⟩ := (StableIndexCount.mem_geomStable_iff hG θ p t).mp ht
    refine ⟨(geomEquiv (stable hG θ p)).symm s, (geomEquiv L.group).injective ?_⟩
    rw [geomEquiv_comp_transport, MulEquiv.apply_symm_apply, hte]

/-- The transported stable centralizer is the subgroup `I_q` over the algebraic closure. -/
theorem range_transport_eq (D : TwistedInnerForm θ L) {x q : Geom L.group}
    (hq : D.translate x (geometricPoint p) = q) :
    SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map
        (stableι hG θ p) ≫ (transport D x).hom) =
      SubgroupFunctor.range (L.stableInclusion q) := by
  have hcl : IsClosedSubgroup (L.stableInclusion q) :=
    (stableCentralizer L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).1
  have hcl' : IsClosedSubgroup ((GroupScheme.baseChange (toAlgebraicClosure F)).map
      (stableι hG θ p) ≫ (transport D x).hom) :=
    ((stableCentralizer hG θ p).1.baseChange (toAlgebraicClosure F)).comp_iso (transport D x)
  have : Smooth ((GroupScheme.baseChange (toAlgebraicClosure F)).obj (stable hG θ p)).X.hom :=
    smooth_baseChange _ _
  have : IsReduced ((GroupScheme.baseChange (toAlgebraicClosure F)).obj
      (stable hG θ p)).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ ((GroupScheme.baseChange (toAlgebraicClosure F)).obj
        (stable hG θ p)).X.hom
  have : IsReduced (stable L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm q)).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (stable L.reductiveClosure L.twistClosure
        ((geomEquiv L.group).symm q)).X.hom
  apply le_antisymm
  · apply SubgroupFunctor.range_le_of_algClosed_points hcl
    intro y hy
    obtain ⟨t, ht, hte⟩ := (mem_transport_range_iff hG p D x y).mp hy
    rw [mem_stableInclusion_iff, ← hte]
    exact (mem_geomStable_iff_mem_I hG p D hq t).mp ht
  · apply SubgroupFunctor.range_le_of_algClosed_points hcl'
    intro y hy
    rw [mem_stableInclusion_iff] at hy
    refine (mem_transport_range_iff hG p D x y).mpr
      ⟨(geomIso (transport D x)).symm (geomEquiv L.group y), ?_, MulEquiv.apply_symm_apply _ _⟩
    rw [mem_geomStable_iff_mem_I hG p D hq, MulEquiv.apply_symm_apply]
    exact hy

/-! ### Special prenorms -/

include hG in
/-- At a special prenorm, `I_q` is stable under the Galois action. -/
theorem smul_mem_I (D : TwistedInnerForm θ L) (A : LPair D) (hA : A.Special)
    (hp : A.IsPrenorm p) (σ : Gal F) {w : Geom L.group} (hw : w ∈ L.I A.point) :
    σ • w ∈ L.I A.point := by
  obtain ⟨x, hx, ha⟩ := hp
  obtain ⟨t, rfl⟩ := (geomIso (transport D x)).surjective w
  have ht := (mem_geomStable_iff_mem_I hG p D hx t).mpr hw
  have h1 := (mem_geomStable_iff_mem_I hG p D hx (σ • t)).mp
    (StableIndexCount.smul_mem_geomStable hG θ p ht σ)
  rw [geomIso_transport_smul, ha] at h1
  obtain ⟨c, hc, hcc⟩ := hA.2 σ
  simpa [mul_assoc] using inv_conj_mem hc hcc h1

/-- The transported isomorphism has inner Galois discrepancy as in the proof of
Labesse III.4.9. -/
theorem identifiesInner (D : TwistedInnerForm θ L) (A : LPair D) (hA : A.Special)
    {x : Geom L.group} (hx : D.translate x (geometricPoint p) = A.point)
    (ha : D.translatedCochain x = A.a) : D.IdentifiesInner hG p A.point x := by
  obtain ⟨c, hc, hcI, hcc⟩ := exists_inner_cochain A.continuous hA.2
  dsimp only [TwistedInnerForm.IdentifiesInner]
  refine ⟨range_transport_eq hG p D hx, c, hc, hcI, fun σ t ht => ?_⟩
  have hσ : σ • geomIso (transport D x) t ∈ L.I A.point :=
    smul_mem_I hG p D A hA ⟨x, hx, ha⟩ σ ((mem_geomStable_iff_mem_I hG p D hx t).mp ht)
  change geomIso (transport D x) (σ • t) = _
  rw [geomIso_transport_smul, ha, hcc σ _ hσ]

include hG in
/-- At a special prenorm, `I_q` descends to the ground field. -/
theorem descendsI (D : TwistedInnerForm θ L) (A : LPair D) (hA : A.Special)
    (hp : A.IsPrenorm p) : L.DescendsI A.point := by
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  let i := L.stableInclusion A.point
  have : IsReduced (stable L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm A.point)).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (stable L.reductiveClosure L.twistClosure
        ((geomEquiv L.group).symm A.point)).X.hom
  have hi : IsClosedSubgroup i := (stableCentralizer L.reductiveClosure L.twistClosure _).1
  have hcl (σ : Gal F) : IsClosedSubgroup (radicalGaloisHom i σ) :=
    (hi.baseChange (galoisBaseMap F (AlgebraicClosure F) σ)).comp_iso
      (descentBaseChangeIso (algebraBaseMap F (AlgebraicClosure F))
        (galoisBaseMap F (AlgebraicClosure F) σ) (galoisBaseMap_over F (AlgebraicClosure F) σ)
        L.group)
  have hle (σ : Gal F) : SubgroupFunctor.range i ≤
      SubgroupFunctor.galoisTransport F (AlgebraicClosure F) L.group σ
        (SubgroupFunctor.range i) := by
    rw [Descent.GaloisInvariantClosedSubgroup.galoisTransport_range_eq]
    apply SubgroupFunctor.range_le_of_algClosed_points (hcl σ)
    intro y hy
    rw [← Descent.GaloisInvariantClosedSubgroup.galoisTransport_range_eq]
    have hy' : y = rationalConjugate F (AlgebraicClosure F) L.group σ
        (rationalConjugate F (AlgebraicClosure F) L.group σ⁻¹ y) := by
      rw [← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]
    rw [hy', rationalConjugate_mem_galoisTransport_iff]
    rw [mem_stableInclusion_iff] at hy ⊢
    have hc := baseChangeCoeffEquiv_rationalConjugate F (AlgebraicClosure F) L.group σ⁻¹ y
    change geomEquiv L.group _ = σ⁻¹ • geomEquiv L.group y at hc
    rw [hc]
    exact smul_mem_I hG p D A hA hp σ⁻¹ hy
  have hinv (σ : Gal F) :
      SubgroupFunctor.range (radicalGaloisHom i σ) = SubgroupFunctor.range i := by
    rw [← Descent.GaloisInvariantClosedSubgroup.galoisTransport_range_eq]
    apply le_antisymm _ (hle σ)
    have h := SubgroupFunctor.galoisTransport_monotone F (AlgebraicClosure F) L.group σ
      (hle σ⁻¹)
    have he := SubgroupFunctor.galoisTransport_inv_apply F (AlgebraicClosure F) L.group σ⁻¹
      (SubgroupFunctor.range i)
    rw [inv_inv] at he
    simpa only [he] using h
  obtain ⟨H₀, j, r, -, hj, hr⟩ := Descent.GaloisInvariantClosedSubgroup.exists_descent hi hinv
  exact ⟨H₀, j, hj, (congrArg SubgroupFunctor.range hr).trans (SubgroupFunctor.range_iso_comp r i)⟩

end SpecialPrenormInner

open SpecialPrenormInner in
/-- The inner-form half of Labesse III.4.9, for every special pair which is a
prenorm of `p θ`, without any regularity hypothesis. -/
theorem TwistedInnerForm.special_descends_identifies {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
    (hG : IsConnectedReductive G) (p : rationalPoints G) (D : TwistedInnerForm θ L)
    (A : LPair D) (hA : A.Special) (hp : A.IsPrenorm p) :
    L.DescendsI A.point ∧
      ∀ x : Geom L.group, D.translate x (geometricPoint p) = A.point →
        D.translatedCochain x = A.a → D.IdentifiesInner hG p A.point x :=
  ⟨descendsI hG p D A hA hp, fun _ hx ha => identifiesInner hG p D A hA hx ha⟩

/-- Descent and innerness for every special prenorm, as in Labesse III.4.9. -/
theorem specialInner : SpecialInnerStatement.{u} :=
  fun hG _ _ D p A hA hp => D.special_descends_identifies hG p A hA hp

end Langlands.Stabilization.TwistedElliptic
