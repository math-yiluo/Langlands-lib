import Langlands.Stabilization.TwistedElliptic.TorusTransferRegular
import Langlands.Stabilization.TwistedElliptic.DerivedCoverMaximalTorusComapProof
import Langlands.GroupScheme.SimplyConnected.FieldExtensionProof
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Transfer of maximal tori to a quasi-split inner form via Steinberg rationality -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TorusTransfer

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem coeff_map (f : G ⟶ H) (x : rationalPoints (overClosure G)) :
    geomEquiv H (x ≫ ((B).map f).hom.hom) = pts f (geomEquiv G x) :=
  GaloisPointComparison.baseChangeCoeffEquiv_map F K f x

/-- Conjugating the lift to a rational point also rationalizes the product
with a rational central factor. -/
theorem descend_fixed {Z C : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ H}
    (hz : IsCentral z) (a : Geom Z) (ha : ∀ σ : Gal F, σ • a = a)
    (p : C ⟶ H) (y v : Geom C) (hv : ∀ σ : Gal F, σ • (v * y * v⁻¹) = v * y * v⁻¹) :
    ∃ x : Geom H, ∀ σ : Gal F, σ • (x * (pts z a * pts p y) * x⁻¹) =
      x * (pts z a * pts p y) * x⁻¹ := by
  refine ⟨pts p v, ?_⟩
  intro σ
  have hc : Commute (pts z a) (pts p v) := commute_of_mem_center (hz _ a) _
  have he : pts p v * (pts z a * pts p y) * (pts p v)⁻¹ = pts z a * pts p (v * y * v⁻¹) := by
    rw [← mul_assoc, ← hc.eq, map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_assoc]
  rw [he, smul_mul', pts_smul, pts_smul, hv, ha]

/-- Pull back a centralizer containment through a homomorphism, allowing a
central factor in the point downstairs. -/
theorem pullback_centralizer {k : Type u} [Field k]
    {Z C A S T : GroupScheme (Spec (CommRingCat.of k))}
    {z : Z ⟶ A} (hz : IsCentral z) (p : C ⟶ A) (j : T ⟶ A) (i : S ⟶ C)
    (hr : SubgroupFunctor.range i = (SubgroupFunctor.range j).comap p)
    (a : rationalPoints Z) (y : rationalPoints C)
    (hcent : ∀ {U : Over (Spec (CommRingCat.of k))} (c : U ⟶ A.X),
      c * (toUnit U ≫ ((a ≫ z.hom.hom) * (y ≫ p.hom.hom))) =
        (toUnit U ≫ ((a ≫ z.hom.hom) * (y ≫ p.hom.hom))) * c →
      ∃ s : U ⟶ T.X, s ≫ j.hom.hom = c)
    {U : Over (Spec (CommRingCat.of k))} (c : U ⟶ C.X)
    (hc : c * (toUnit U ≫ y) = (toUnit U ≫ y) * c) :
    ∃ s : U ⟶ S.X, s ≫ i.hom.hom = c := by
  apply SubgroupFunctor.mem_range.mp
  rw [hr]
  change c ≫ p.hom.hom ∈ (SubgroupFunctor.range j).carrier U
  apply SubgroupFunctor.mem_range.mpr
  apply hcent
  have hcomm := hz.commute_values p U (toUnit U ≫ a) c
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← mul_assoc,
    ← hcomm.eq, mul_assoc, mul_assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, hc]

set_option maxHeartbeats 1000000 in
/-- A uniform power suffices for Steinberg rationality of stable classes in `H`
whose power has centralizer contained in a geometric maximal torus. -/
theorem exists_fixed_power [CharZero F] (hH : IsQuasiSplit H) :
    ∃ N : ℕ, 0 < N ∧ ∀ (w : Geom H),
      (∀ σ : Gal F, ∃ g : Geom H, σ • w = g * w * g⁻¹) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ overClosure H),
      IsMaximalTorus j →
      (∀ {U : Over (Spec (CommRingCat.of K))} (c : U ⟶ (overClosure H).X),
        c * (toUnit U ≫ (geomEquiv H).symm (w ^ N)) =
          (toUnit U ≫ (geomEquiv H).symm (w ^ N)) * c →
        ∃ s : U ⟶ T.X, s ≫ j.hom.hom = c) →
      ∃ x : Geom H, ∀ σ : Gal F, σ • (x * w ^ N * x⁻¹) = x * w ^ N * x⁻¹ := by
  obtain ⟨D, C, d, π, hp⟩ := simplyConnectedDerivedCoverExistence F H hH.isConnectedReductive
  obtain ⟨Z, z, N, hN, hz, hdec⟩ := stable_decomposition hp
  refine ⟨N, hN, ?_⟩
  intro w hw T j hj hcent
  obtain ⟨a, y, hy, ha, hstab⟩ := hdec w hw
  have hsc := hp.isSimplyConnectedCover.isSimplyConnected
  have hqs := centralIsogenyQuasiSplitLift F C D π hp.isSimplyConnectedCover.isCentralIsogeny
    hsc.isSemisimple.isConnectedReductive (isQuasiSplit_derived hH hp.isDerivedSubgroup)
  have : IsAffineHom H.X.hom := hH.isConnectedReductive.isAffineHom
  have hpK : IsSimplyConnectedDerivedCover ((B).map d) ((B).map π) :=
    ⟨hH.isConnectedReductive.baseChange_toAlgebraicClosure,
      hp.isDerivedSubgroup.baseChange_algebra K,
      isSimplyConnectedCover_fieldExtension F K C D π hp.isSimplyConnectedCover⟩
  obtain ⟨S, i, hi, hr⟩ := derivedCoverMaximalTorusComap K _ _ _ _ _ hpK T j hj
  rw [← Functor.map_comp] at hr
  have hdecK : (geomEquiv H).symm (w ^ N) =
      ((geomEquiv Z).symm a ≫ ((B).map z).hom.hom) *
      ((geomEquiv C).symm y ≫ ((B).map (π ≫ d)).hom.hom) := by
    apply (geomEquiv H).injective
    rw [MulEquiv.apply_symm_apply, map_mul, coeff_map, coeff_map,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hy]
  -- The inverse image of the torus contains the full centralizer of the lift.
  have hcentC : ∀ {U : Over (Spec (CommRingCat.of K))} (c : U ⟶ (overClosure C).X),
      c * (toUnit U ≫ (geomEquiv C).symm y) = (toUnit U ≫ (geomEquiv C).symm y) * c →
      ∃ s : U ⟶ S.X, s ≫ i.hom.hom = c := by
    rw [hdecK] at hcent
    exact pullback_centralizer (hz.baseChange (toAlgebraicClosure F))
      ((B).map (π ≫ d)) j i hr ((geomEquiv Z).symm a) ((geomEquiv C).symm y) hcent
  obtain ⟨v, hv⟩ := fixed_conjugate hsc hqs y i hi.1 hi.2.1 hcentC hstab
  rw [hy]
  exact descend_fixed hz a ha (π ≫ d) y v hv

/-- A section is fixed in coefficient coordinates. -/
theorem fixed_section (p : rationalPoints G) (σ : Gal F) :
    σ • geomEquiv G (baseChangeSectionHom (toAlgebraicClosure F) G p) =
      geomEquiv G (baseChangeSectionHom (toAlgebraicClosure F) G p) := by
  have he : geomEquiv G (baseChangeSectionHom (toAlgebraicClosure F) G p) = toUnit _ ≫ p := by
    change baseChangeBasePointsEquiv (toAlgebraicClosure F) G _ = _
    rw [baseChangeSectionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    change (Over.homMk (U := Over.mk (toAlgebraicClosure F)) (V := Over.mk (𝟙 _))
      (toAlgebraicClosure F) (by simp)) ≫ p = toUnit _ ≫ p
    congr 1
  rw [he]
  change G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K)) _ = _
  rw [affinePointMap_apply]
  change _ ≫ (toUnit _ ≫ p) = toUnit _ ≫ p
  rw [← Category.assoc]
  exact congrArg (· ≫ p) (toUnit_unique _ _)

/-- Taking an isomorphism of the ambient group preserves the all-test
centralizer bound. -/
theorem centralizer_map {k : Type u} [Field k] {A A' T : GroupScheme (Spec (CommRingCat.of k))}
    (e : A ≅ A') (j : T ⟶ A) (r : rationalPoints A)
    (hr : ∀ {U : Over (Spec (CommRingCat.of k))} (c : U ⟶ A.X),
      c * (toUnit U ≫ r) = (toUnit U ≫ r) * c → ∃ s : U ⟶ T.X, s ≫ j.hom.hom = c)
    {U : Over (Spec (CommRingCat.of k))} (c : U ⟶ A'.X)
    (hc : c * (toUnit U ≫ (r ≫ e.hom.hom.hom)) = (toUnit U ≫ (r ≫ e.hom.hom.hom)) * c) :
    ∃ s : U ⟶ T.X, s ≫ (j ≫ e.hom).hom.hom = c := by
  have h1 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) e.hom_inv_id
  have h2 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) e.inv_hom_id
  have hc' := congrArg (· ≫ e.inv.hom.hom) hc
  simp only [MonObj.mul_comp, Category.assoc, h1, Category.comp_id] at hc'
  obtain ⟨s, hs⟩ := hr _ hc'
  exact ⟨s, by rw [Grp.comp_hom_hom, ← Category.assoc, hs, Category.assoc, h2, Category.comp_id]⟩

/-- The discrepancy after rationalizing a point centralizes that point
when pulled back to the original coordinates. -/
theorem commute_discrepancy (w g x : Geom H) (σ : Gal F)
    (hw : w = g * (σ • w) * g⁻¹)
    (hx : σ • (x * w * x⁻¹) = x * w * x⁻¹) :
    Commute (g * (σ • x)⁻¹ * x) w := by
  rw [smul_mul', smul_mul', smul_inv'] at hx
  have he : (g * (σ • x)⁻¹ * x) * w * (g * (σ • x)⁻¹ * x)⁻¹ = w := by
    calc
      _ = g * (σ • x)⁻¹ * (x * w * x⁻¹) * (σ • x) * g⁻¹ := by group
      _ = g * (σ • w) * g⁻¹ := by rw [← hx]; group
      _ = w := hw.symm
  exact (mul_inv_eq_iff_eq_mul.mp he)

end TorusTransfer

open TorusTransfer in
set_option maxHeartbeats 1500000 in
/-- Transfer of a maximal torus by rationalizing a suitably chosen power
of a point in the given torus. -/
theorem quasiSplitTorusTransfer : QuasiSplitTorusTransferStatement.{u} := by
  intro F _ _ G H hG hH ψ u hu T t ht
  let K := AlgebraicClosure F
  let b := toAlgebraicClosure F
  let B := GroupScheme.baseChange b
  let S := (CommGroupScheme.baseChange b).obj T
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have htK := (maximalTorusBaseChange F K G T t ht.1 ht.2.1).mp ht
  have hj : IsMaximalTorus (T := S) (B.map t ≫ ψ.hom) := htK.comp_iso ψ
  obtain ⟨N, hN, hrat⟩ := exists_fixed_power hH
  obtain ⟨p, hp⟩ := exists_rationalPoint_pow_stronglyRegular hG ht T ht.1 (Iso.refl _) N hN
  let r : rationalPoints (overClosure G) :=
    rationalPoints.map (B.map t) (baseChangeSectionHom b T.toGrp p)
  let w := geomIso ψ (geomEquiv G r)
  have hw (σ : Gal F) : w = u σ * (σ • w) * (u σ)⁻¹ := by
    have hf : σ • geomEquiv G r = geomEquiv G r := by
      change σ • geomEquiv G (_ ≫ (B.map t).hom.hom) = geomEquiv G (_ ≫ (B.map t).hom.hom)
      rw [coeff_map, pts_smul, fixed_section]
    exact (congrArg (geomIso ψ) hf.symm).trans (hu σ _)
  have hstable (σ : Gal F) : ∃ g : Geom H, σ • w = g * w * g⁻¹ := by
    refine ⟨(u σ)⁻¹, ?_⟩
    calc
      _ = (u σ)⁻¹ * (u σ * (σ • w) * (u σ)⁻¹) * ((u σ)⁻¹)⁻¹ := by group
      _ = _ := by rw [← hw σ]
  have him : (geomEquiv H).symm (w ^ N) = (r ^ N) ≫ ψ.hom.hom.hom := by
    simp only [w, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_pow,
      rationalPoints.mapEquiv_apply, rationalPoints.map_apply]
    exact (map_pow (rationalPoints.map ψ.hom) r N).symm
  have hcent : ∀ {U : Over (Spec (CommRingCat.of K))} (c : U ⟶ (overClosure H).X),
      c * (toUnit U ≫ (geomEquiv H).symm (w ^ N)) =
        (toUnit U ≫ (geomEquiv H).symm (w ^ N)) * c →
      ∃ s : U ⟶ S.X, s ≫ (B.map t ≫ ψ.hom).hom.hom = c := by
    rw [him]
    exact fun c hc => centralizer_map ψ (B.map t) (r ^ N) hp c hc
  obtain ⟨x, hx⟩ := hrat w hstable S _ hj hcent
  refine ⟨x, ?_⟩
  intro σ
  let c := u σ * (σ • x)⁻¹ * x
  have hwN : w ^ N = u σ * (σ • (w ^ N)) * (u σ)⁻¹ := by
    have he := congrArg (· ^ N) (hw σ)
    rw [conj_pow] at he
    have hs : σ • (w ^ N) = (σ • w) ^ N :=
      map_pow (MulDistribMulAction.toMonoidHom (Geom H) σ) w N
    rw [hs, ← he]
  have hc : Commute c (w ^ N) := commute_discrepancy _ _ _ σ hwN (hx σ)
  obtain ⟨s, hs⟩ := hcent (U := 𝟙_ (Over (Spec (CommRingCat.of K)))) ((geomEquiv H).symm c) (by
    rw [toUnit_unit, Category.id_comp]
    exact (hc.map (geomEquiv H).symm.toMonoidHom).eq)
  refine ⟨geomEquiv T.toGrp s, ?_⟩
  have hc' : geomIso ψ (pts t (geomEquiv T.toGrp s)) = c := by
    rw [← coeff_map]
    simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      rationalPoints.mapEquiv_apply, rationalPoints.map_apply]
    rw [Category.assoc, ← Grp.comp_hom_hom, hs, MulEquiv.apply_symm_apply]
  change x * u σ * (σ • x)⁻¹ = x * geomIso ψ (pts t (geomEquiv T.toGrp s)) * x⁻¹
  rw [hc']
  dsimp only [c]
  group

end Langlands.Stabilization.TwistedElliptic
