import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescent
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleSubproductGalois
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction

/-! # Proof of the descent of the stable centralizer of a semi-special point

Labesse, *Stable twisted trace formula: elliptic terms*, Lemma III.4.2, p. 503.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroup

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of K))}
  {i : H ⟶ (GroupScheme.baseChange (algebraBaseMap k K)).obj G}

instance galoisBaseMap_isIso (σ : K ≃ₐ[k] K) : IsIso (galoisBaseMap k K σ) :=
  isIso_SpecMap_iff.mpr σ.bijective

instance galoisTranslate_isReduced (σ : K ≃ₐ[k] K) [IsReduced H.X.left] :
    IsReduced ((GroupScheme.baseChange (galoisBaseMap k K σ)).obj H).X.left := by
  change IsReduced (pullback H.X.hom (galoisBaseMap k K σ))
  exact isReduced_of_isOpenImmersion (pullback.fst H.X.hom (galoisBaseMap k K σ))

instance galoisTranslate_locallyOfFiniteType (σ : K ≃ₐ[k] K) [LocallyOfFiniteType H.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (galoisBaseMap k K σ)).obj H).X.hom := by
  change LocallyOfFiniteType (pullback.snd H.X.hom (galoisBaseMap k K σ))
  infer_instance

omit [IsAlgClosed K] in
theorem galoisTransport_range_eq (σ : K ≃ₐ[k] K) :
    SubgroupFunctor.galoisTransport k K G σ (SubgroupFunctor.range i) =
      SubgroupFunctor.range (radicalGaloisHom i σ) :=
  SubgroupFunctor.descentTransport_range (algebraBaseMap k K) (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) G i

/-- A closed subgroup with reduced source of finite type over an algebraically
closed Galois extension is invariant under every Galois translation as soon as its
rational points are stable under coefficient conjugation. -/
theorem range_radicalGaloisHom_eq_of_points [IsReduced H.X.left] [LocallyOfFiniteType H.X.hom]
    (hi : IsClosedSubgroup i)
    (h : ∀ (σ : K ≃ₐ[k] K)
      (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)),
      x ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) →
        GaloisPointComparison.rationalConjugate k K G σ x ∈
          (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)))
    (σ : K ≃ₐ[k] K) :
    SubgroupFunctor.range (radicalGaloisHom i σ) = SubgroupFunctor.range i := by
  have key (τ : K ≃ₐ[k] K) :
      SubgroupFunctor.galoisTransport k K G τ (SubgroupFunctor.range i) ≤
        SubgroupFunctor.range i := by
    rw [galoisTransport_range_eq]
    apply SubgroupFunctor.range_le_of_algClosed_points hi
    intro y hy
    rw [← galoisTransport_range_eq] at hy
    have hy' : GaloisPointComparison.rationalConjugate k K G τ
        ((GaloisPointComparison.rationalConjugate k K G τ).symm y) ∈
          (SubgroupFunctor.galoisTransport k K G τ (SubgroupFunctor.range i)).carrier
            (Over.mk (𝟙 _)) := by
      simpa only [MulEquiv.apply_symm_apply] using hy
    have hx := (GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff k K G τ
      (SubgroupFunctor.range i) _).mp hy'
    simpa only [MulEquiv.apply_symm_apply] using h τ _ hx
  apply le_antisymm
  · rw [← galoisTransport_range_eq]
    exact key σ
  · calc SubgroupFunctor.range i
        = SubgroupFunctor.galoisTransport k K G σ
            (SubgroupFunctor.galoisTransport k K G σ⁻¹ (SubgroupFunctor.range i)) := by
          have := SubgroupFunctor.galoisTransport_inv_apply k K G σ⁻¹ (SubgroupFunctor.range i)
          rw [inv_inv] at this
          exact this.symm
      _ ≤ SubgroupFunctor.galoisTransport k K G σ (SubgroupFunctor.range i) :=
          SubgroupFunctor.galoisTransport_monotone k K G σ (key σ⁻¹)
      _ = SubgroupFunctor.range (radicalGaloisHom i σ) := galoisTransport_range_eq σ

omit [IsAlgClosed K] in
/-- Rational points of the base change of a ground-field subgroup functor are
stable under coefficient conjugation. -/
theorem rationalConjugate_mem_baseChange (F₀ : SubgroupFunctor G) (σ : K ≃ₐ[k] K)
    (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (hx : x ∈ (F₀.baseChange (algebraBaseMap k K)).carrier (Over.mk (𝟙 _))) :
    GaloisPointComparison.rationalConjugate k K G σ x ∈
      (F₀.baseChange (algebraBaseMap k K)).carrier (Over.mk (𝟙 _)) := by
  have h := (GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff k K G σ
    (F₀.baseChange (algebraBaseMap k K)) x).mpr hx
  have he : SubgroupFunctor.galoisTransport k K G σ (F₀.baseChange (algebraBaseMap k K)) =
      F₀.baseChange (algebraBaseMap k K) :=
    SubgroupFunctor.descentTransport_baseChange (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) G F₀
  rwa [he] at h

/-- Coefficient conjugation preserves the rational points of the identity
component of a smooth closed subgroup as soon as it takes them into the
subgroup itself. -/
theorem rationalConjugate_mem_identityComponent_range
    {Cg : GroupScheme (Spec (CommRingCat.of K))} [Smooth Cg.X.hom] [IsAffineHom Cg.X.hom]
    {c : Cg ⟶ (GroupScheme.baseChange (algebraBaseMap k K)).obj G} (hc : IsClosedSubgroup c)
    (σ : K ≃ₐ[k] K)
    (h : ∀ d ∈ (SubgroupFunctor.range (identityComponentι Cg ≫ c)).carrier (Over.mk (𝟙 _)),
      GaloisPointComparison.rationalConjugate k K G σ d ∈
        (SubgroupFunctor.range c).carrier (Over.mk (𝟙 _)))
    (d : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (hd : d ∈ (SubgroupFunctor.range (identityComponentι Cg ≫ c)).carrier (Over.mk (𝟙 _))) :
    GaloisPointComparison.rationalConjugate k K G σ d ∈
      (SubgroupFunctor.range (identityComponentι Cg ≫ c)).carrier (Over.mk (𝟙 _)) := by
  have : IsReduced (identityComponent Cg).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K
      (identityComponent Cg).X.left (identityComponent Cg).X.hom
  have : ConnectedSpace
      ((GroupScheme.baseChange (galoisBaseMap k K σ)).obj (identityComponent Cg)).X.left :=
    connectedSpace_baseChange_of_isIso _ _
  have hpts : (SubgroupFunctor.range
      (radicalGaloisHom (identityComponentι Cg ≫ c) σ)).carrier (Over.mk (𝟙 _)) ≤
        (SubgroupFunctor.range c).carrier (Over.mk (𝟙 _)) := by
    intro y hy
    rw [← galoisTransport_range_eq] at hy
    have hy' : GaloisPointComparison.rationalConjugate k K G σ
        ((GaloisPointComparison.rationalConjugate k K G σ).symm y) ∈
          (SubgroupFunctor.galoisTransport k K G σ
            (SubgroupFunctor.range (identityComponentι Cg ≫ c))).carrier (Over.mk (𝟙 _)) := by
      simpa only [MulEquiv.apply_symm_apply] using hy
    have hx := (GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff k K G σ
      (SubgroupFunctor.range (identityComponentι Cg ≫ c)) _).mp hy'
    simpa only [MulEquiv.apply_symm_apply] using h _ hx
  have hf := SubgroupFunctor.factorOfAlgClosedPoints_comp hc hpts
  have hle : SubgroupFunctor.range (radicalGaloisHom (identityComponentι Cg ≫ c) σ) ≤
      SubgroupFunctor.range (identityComponentι Cg ≫ c) := by
    apply SubgroupFunctor.range_le_of_factor
      (IdentityComponent.factor Cg (SubgroupFunctor.factorOfAlgClosedPoints hc hpts))
    rw [IdentityComponent.factor_identityComponentι_assoc, hf]
  have hmem := (GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff k K G σ
    (SubgroupFunctor.range (identityComponentι Cg ≫ c)) d).mpr hd
  rw [galoisTransport_range_eq] at hmem
  exact hle _ hmem

end Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroup

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

variable {F : Type u} [Field F] [NumberField F]

instance stableReduced (L : QuasiSplitChart F) (q : Geom L.group) :
    IsReduced (stable L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).X.left :=
  Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
    (AlgebraicClosure F)
    (stable L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).X.left
    (stable L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).X.hom

/-- A closed descent of the geometric stable centralizer exists as soon as its
geometric points are stable under coefficient conjugation. -/
theorem StableModel.nonempty_of_points (L : QuasiSplitChart F) (q : Geom L.group)
    (h : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (x : rationalPoints (overClosure L.group)),
      x ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _)) →
        GaloisPointComparison.rationalConjugate F (AlgebraicClosure F) L.group σ x ∈
          (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _))) :
    Nonempty (StableModel L q) := by
  have hG := L.quasiSplit.isConnectedReductive
  let := hG.isAffineHom
  have hi : IsClosedSubgroup (L.stableInclusion q) := StableIndexCount.stableι_closed _ _ _
  obtain ⟨H₀, j, r, hA, hj, hr⟩ := Descent.GaloisInvariantClosedSubgroup.exists_descent hi
    (Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hi h)
  let : IsAffineHom H₀.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType H₀.X.hom := by
    let := hG.smooth
    have : IsClosedImmersion j.hom.hom.left := hj
    rw [← Over.w j.hom.hom]
    infer_instance
  exact ⟨⟨H₀, j, affineCartierSmooth F _ inferInstance inferInstance, inferInstance, hj,
    by rw [hr, SubgroupFunctor.range_iso_comp]⟩⟩

omit [NumberField F] in
/-- The geometric twisted centre is the base change of the twisted centre over
the ground field. -/
theorem twistedCenter_twistClosure (L : QuasiSplitChart F) :
    twistedCenter L.twistClosure =
      (twistedCenter L.twist).baseChange (algebraBaseMap F (AlgebraicClosure F)) := by
  unfold twistedCenter
  rw [SubgroupFunctor.inf_baseChange,
    FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange, ← center_baseChange]
  rfl

omit [NumberField F] in
/-- Points of a subgroup functor of the geometric base change are tested equally
by the identity of `Spec F̄` and by the spectrum of `F̄` as an `F̄`-algebra. -/
theorem mem_carrier_iff_rationalCoeffEquiv (L : QuasiSplitChart F)
    (A : SubgroupFunctor (overClosure L.group)) (z : rationalPoints (overClosure L.group)) :
    z ∈ A.carrier (Over.mk (𝟙 _)) ↔
      GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group) z ∈
        A.carrier ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (AlgebraicClosure F)))) := by
  let e := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso (AlgebraicClosure F)
  change _ ↔ e.hom ≫ z ∈ _
  refine ⟨fun h => A.comp_mem e.hom h, ?_⟩
  intro h
  simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using A.comp_mem e.inv h

/-- For a semi-special point `q`, coefficient conjugation preserves the geometric
points of the stable centralizer of `q θ*`. -/
theorem rationalConjugate_mem_stable (L : QuasiSplitChart F) (q : Geom L.group)
    (hq : L.SemiSpecial q) (σ : Gal F) (x : rationalPoints (overClosure L.group))
    (hx : x ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _))) :
    GaloisPointComparison.rationalConjugate F (AlgebraicClosure F) L.group σ x ∈
      (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _)) := by
  let p := (geomEquiv L.group).symm q
  let C := full L.reductiveClosure L.twistClosure p
  have hS := stableCentralizer L.reductiveClosure L.twistClosure p
  have hDI := hS.2.1
  have hZI := hS.2.2.1
  -- Product decomposition of `x` on rational points.
  obtain ⟨z', hz', d', hd', hzd⟩ :=
    (hS.2.2.2.2.1 (AlgebraicClosure F) _).mp ((mem_carrier_iff_rationalCoeffEquiv L _ x).mp hx)
  obtain ⟨z, rfl⟩ :=
    (GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group)).surjective z'
  obtain ⟨d, rfl⟩ :=
    (GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group)).surjective d'
  have hz := (mem_carrier_iff_rationalCoeffEquiv L _ z).mpr hz'
  have hd := (mem_carrier_iff_rationalCoeffEquiv L _ d).mpr hd'
  have hxzd : x = z * d :=
    (GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group)).injective
      (by rw [map_mul, hzd])
  subst hxzd
  rw [map_mul]
  refine mul_mem (hZI _ ?_) (hDI _ ?_)
  · -- The twisted centre is defined over `F`.
    rw [twistedCenter_twistClosure] at hz ⊢
    exact Descent.GaloisInvariantClosedSubgroup.rationalConjugate_mem_baseChange _ σ z hz
  · -- The neutral component of the full centralizer.
    refine Descent.GaloisInvariantClosedSubgroup.rationalConjugate_mem_identityComponent_range
      (c := C.hom) C.closed σ ?_ d hd
    intro d hd
    have hdC : d ∈ (SubgroupFunctor.range C.hom).carrier (Over.mk (𝟙 _)) :=
      SubgroupFunctor.range_le_of_factor (identityComponentι C.group) rfl _ hd
    rw [StableIndexCount.mem_full_iff, GroupScheme.constantPoint_self] at hdC ⊢
    set rC := GaloisPointComparison.rationalConjugate F (AlgebraicClosure F) L.group σ
    have h1 : rC (d ≫ L.twistClosure.hom.hom.hom) = rC d ≫ L.twistClosure.hom.hom.hom :=
      GaloisPointComparison.rationalConjugate_naturality F (AlgebraicClosure F) L.twist.hom σ d
    have h2 : rC p * (rC d ≫ L.twistClosure.hom.hom.hom) * (rC p)⁻¹ = rC d := by
      rw [← h1, ← map_inv, ← map_mul, ← map_mul, hdC]
    have hrC (y : rationalPoints (overClosure L.group)) :
        geomEquiv L.group (rC y) = σ • geomEquiv L.group y :=
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate _ _ _ _ _
    have hdJ : geomEquiv L.group d ∈ L.J q := by
      refine le_sup_left (a := L.connectedPoints q) ?_
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hd
      exact ⟨d, ⟨y, hy⟩, rfl⟩
    have hζ : geomEquiv L.group (p * (rC p)⁻¹) = q * (σ • q)⁻¹ := by
      rw [map_mul, map_inv, hrC, MulEquiv.apply_symm_apply]
    have hcomm : (p * (rC p)⁻¹) * rC d = rC d * (p * (rC p)⁻¹) := by
      apply (geomEquiv L.group).injective
      rw [map_mul (geomEquiv L.group) (p * (rC p)⁻¹), map_mul (geomEquiv L.group) (rC d), hζ,
        hrC]
      exact ((Subgroup.mem_centralizer_iff.mp (hq.2.2 σ).2) _
        ((hq.2.1 σ _).mpr hdJ)).symm
    calc p * (rC d ≫ L.twistClosure.hom.hom.hom) * p⁻¹
        = (p * (rC p)⁻¹) * (rC p * (rC d ≫ L.twistClosure.hom.hom.hom) * (rC p)⁻¹) *
            (p * (rC p)⁻¹)⁻¹ := by group
      _ = (p * (rC p)⁻¹) * rC d * (p * (rC p)⁻¹)⁻¹ := by rw [h2]
      _ = rC d := by rw [hcomm, mul_inv_cancel_right]

/-- A semi-special point has a closed model over `F` of its geometric stable
centralizer. -/
theorem StableModel.nonempty_of_semiSpecial (L : QuasiSplitChart F) (q : Geom L.group)
    (hq : L.SemiSpecial q) : Nonempty (StableModel L q) :=
  StableModel.nonempty_of_points L q (rationalConjugate_mem_stable L q hq)

/-- A special point has a closed model over `F` of its geometric stable
centralizer. -/
theorem StableModel.nonempty_of_isSpecialPoint {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) (q : Geom L.group)
    (hq : D.IsSpecialPoint q) : Nonempty (StableModel L q) := by
  obtain ⟨A, rfl, hA⟩ := hq
  exact StableModel.nonempty_of_semiSpecial L A.point hA.1

/-- Labesse III.4.2, from semi-special to defined over the ground field. -/
theorem semiSpecialDescent : SemiSpecialDescentStatement.{u} :=
  fun L q hq => StableModel.nonempty_of_semiSpecial L q hq

end Langlands.Stabilization.TwistedElliptic
