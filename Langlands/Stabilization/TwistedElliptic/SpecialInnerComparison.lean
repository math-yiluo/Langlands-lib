import Langlands.Stabilization.TwistedElliptic.SpecialPairsSteps
import Langlands.Stabilization.TwistedElliptic.PrenormProof
import Langlands.Stabilization.TwistedElliptic.InnerComparison
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof

/-! # Conjugation on geometric stable centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer GaloisH1 PrenormTransport InnerFormTransport

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem mem_I_iff {x : rationalPoints (overClosure L.group)} :
    geomEquiv L.group x ∈ L.I q ↔
      x ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _)) := by
  constructor
  · rintro ⟨z, hz, he⟩
    obtain rfl := (geomEquiv L.group).injective he
    exact hz
  · exact fun h => ⟨x, h, rfl⟩

/-- A model realizes the given stable subgroup on geometric points. -/
theorem StableModel.range_onPoints (M : StableModel L q) :
    (onPoints M.i).range = L.I q := by
  ext g
  obtain ⟨x, rfl⟩ := (geomEquiv L.group).surjective g
  rw [mem_I_iff, ← M.geometric]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (geomEquiv M.I).surjective z
    refine ⟨w, (geomEquiv L.group).injective ?_⟩
    exact (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i w).trans hz
  · rintro ⟨w, rfl⟩
    exact ⟨geomEquiv M.I w,
      (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i w).symm⟩

theorem StableModel.smul_mem (M : StableModel L q) (σ : Gal F)
    {g : Geom L.group} (hg : g ∈ L.I q) : σ • g ∈ L.I q := by
  rw [← M.range_onPoints] at hg ⊢
  obtain ⟨z, rfl⟩ := hg
  exact ⟨σ • z, onPoints_smul M.i σ z⟩

private theorem range_eq_of_points {K : Type u} [Field K] [IsAlgClosed K]
    {H I J : GroupScheme (Spec (CommRingCat.of K))} [Smooth I.X.hom] [Smooth J.X.hom]
    {i : I ⟶ H} {j : J ⟶ H} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (he : ∀ x : rationalPoints H, x ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) ↔
      x ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))) :
    SubgroupFunctor.range i = SubgroupFunctor.range j := by
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ I.X.hom
  have : IsReduced J.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ J.X.hom
  apply le_antisymm
  · exact SubgroupFunctor.range_le_of_factor _
      (SubgroupFunctor.factorOfAlgClosedPoints_comp hj (fun x => (he x).mp))
  · exact SubgroupFunctor.range_le_of_factor _
      (SubgroupFunctor.factorOfAlgClosedPoints_comp hi (fun x => (he x).mpr))

/-- Ordinary conjugation takes the geometric stable subgroup of the source
onto that of the twisted conjugate. -/
theorem StableModel.range_conj (M : StableModel L q) (hy : (geomChart L.twist).conj y q = r) :
    SubgroupFunctor.range (((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i) ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹)).hom) =
      SubgroupFunctor.range (L.stableInclusion r) := by
  let e := (overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹)
  have hc : IsClosedSubgroup e.hom := IsClosedSubgroup.of_iso e
  apply range_eq_of_points ((M.closed.baseChange _).comp hc) (StableIndexCount.stableι_closed _ _ _)
  intro x
  rw [← mem_I_iff, ← hy, I_conj, ← M.range_onPoints]
  have hmap : ∀ w : rationalPoints (overClosure M.I),
      geomEquiv L.group (rationalPoints.map (((GroupScheme.baseChange
        (toAlgebraicClosure F)).map M.i) ≫ e.hom) w) =
        y⁻¹ * onPoints M.i (geomEquiv M.I w) * y := by
    intro w
    have h := geomIso_innerIso y⁻¹ (onPoints M.i (geomEquiv M.I w))
    rw [inv_inv] at h
    refine Eq.trans ?_ h
    have hm : geomEquiv L.group (rationalPoints.map ((GroupScheme.baseChange
        (toAlgebraicClosure F)).map M.i) w) = onPoints M.i (geomEquiv M.I w) :=
      GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i w
    rw [← hm]
    simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    apply congrArg (geomEquiv L.group)
    rfl
  change (∃ w : rationalPoints (overClosure M.I), rationalPoints.map
    (((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i) ≫ e.hom) w = x) ↔ _
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨geomEquiv M.I w, ?_⟩
    rw [hmap]
    group
  · rintro ⟨g, hg⟩
    obtain ⟨w, rfl⟩ := (geomEquiv M.I).surjective g
    refine ⟨w, (geomEquiv L.group).injective ?_⟩
    rw [hmap, hg]
    group

theorem LPair.Special.exists_lc_inner {A : LPair D} (h : A.Special) :
    ∃ c : Gal F → Geom L.group, IsLocallyConstant c ∧ (∀ σ, c σ ∈ L.I A.point) ∧
      ∀ σ t, t ∈ L.I A.point → A.a σ * t * (A.a σ)⁻¹ = c σ * t * (c σ)⁻¹ := by
  classical
  have hc : ∀ a : Geom L.group, ∃ c ∈ L.I A.point, a ∈ Set.range A.a →
      ∀ t ∈ L.I A.point, a * t * a⁻¹ = c * t * c⁻¹ := by
    intro a
    by_cases ha : a ∈ Set.range A.a
    · obtain ⟨σ, rfl⟩ := ha
      obtain ⟨c, hc, ht⟩ := h.2 σ
      exact ⟨c, hc, fun _ => ht⟩
    · exact ⟨1, one_mem _, fun h => (ha h).elim⟩
  choose c hm ht using hc
  exact ⟨c ∘ A.a, A.continuous.comp c, fun σ => hm _,
    fun σ => ht _ (Set.mem_range_self σ)⟩

theorem TwistedInnerForm.Identifies.conj_mem (h : D.Identifies q r y)
    {g : Geom L.group} (hg : g ∈ L.I q) : y⁻¹ * g * y ∈ L.I r := by
  rw [← h.1, I_conj]
  rwa [show y * (y⁻¹ * g * y) * y⁻¹ = g by group]

omit [NumberField F] in
theorem QuasiSplitChart.lc_conjugator (L : QuasiSplitChart F) (y : Geom L.group) :
    IsLocallyConstant (fun σ : Gal F => σ • y) := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.quasiSplit.isConnectedReductive.smooth
  exact StableIndexCount.smul_locallyConstant L.group y

/-- On the stable subgroup the discrepancy of geometric conjugation is inner,
with a locally constant implementer in the target stable subgroup. -/
theorem TwistedInnerForm.Identifies.inner (h : D.Identifies q r y)
    (M : StableModel L q) (N : StableModel L r) :
    ∃ c : Gal F → Geom L.group, IsLocallyConstant c ∧ (∀ σ, c σ ∈ L.I r) ∧
      ∀ σ g, g ∈ L.I q → y⁻¹ * (σ • g) * y =
        c σ * (σ • (y⁻¹ * g * y)) * (c σ)⁻¹ := by
  obtain ⟨A, B, hA, hB, ha, hb, herr⟩ := h.2
  obtain ⟨a, lca, ma, ea⟩ := ha.exists_lc_inner
  obtain ⟨b, lcb, mb, eb⟩ := hb.exists_lc_inner
  rw [hA] at ma ea
  rw [hB] at mb eb
  let u := fun σ => y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹
  have lcu : IsLocallyConstant u :=
    (((IsLocallyConstant.const y).mul B.continuous).mul
      (L.lc_conjugator y).inv).mul A.continuous.inv
  let v := fun σ => y⁻¹ * (u σ * a σ) * y
  have lcv : IsLocallyConstant v :=
    (lcu.mul lca).comp (fun x => y⁻¹ * x * y)
  have mv : ∀ σ, v σ ∈ L.I r := fun σ => h.conj_mem (mul_mem (herr σ) (ma σ))
  refine ⟨fun σ => (v σ)⁻¹ * b σ, lcv.inv.mul lcb,
    fun σ => mul_mem (inv_mem (mv σ)) (mb σ), ?_⟩
  intro σ g hg
  have ht : b σ * (σ • (y⁻¹ * g * y)) * (b σ)⁻¹ =
      v σ * (y⁻¹ * (σ • g) * y) * (v σ)⁻¹ := by
    rw [← eb σ _ (N.smul_mem σ (h.conj_mem hg))]
    calc
      _ = y⁻¹ * u σ * (A.a σ * (σ • g) * (A.a σ)⁻¹) * (u σ)⁻¹ * y := by
        dsimp only [u]
        rw [smul_mul', smul_mul', smul_inv']
        group
      _ = _ := by
        rw [ea σ _ (M.smul_mem σ hg)]
        dsimp only [v]
        group
  calc
    _ = (v σ)⁻¹ * (v σ * (y⁻¹ * (σ • g) * y) * (v σ)⁻¹) * v σ := by group
    _ = _ := by rw [← ht]; group

theorem TwistedInnerForm.Identifies.symm (h : D.Identifies q r y) : D.Identifies r q y⁻¹ := by
  obtain ⟨hy, A, B, hA, hB, ha, hb, h⟩ := h
  refine ⟨?_, B, A, hB, hA, hb, ha, fun σ => ?_⟩
  · rw [← hy, ← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
      TwistedSpace.one_left, TwistedSpace.right_one]
  rw [← hy, I_conj]
  have e : y * (y⁻¹ * A.a σ * (σ • y⁻¹)⁻¹ * (B.a σ)⁻¹) * y⁻¹ =
      (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹)⁻¹ := by
    rw [smul_inv']
    group
  rw [e]
  exact (L.I q).inv_mem (h σ)

/-- A specified identification gives an inner comparison, including the
locally constant discrepancies on the ambient group and on the subgroup. -/
theorem TwistedInnerForm.Identifies.innerComparison (h : D.Identifies q r y)
    (M : StableModel L q) (N : StableModel L r) :
    InnerComparison M.i r ((overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹)) := by
  refine ⟨?_, M.range_conj h.1, ?_, ?_⟩
  · obtain ⟨_, B, _, hB, _, hb, _⟩ := h.2
    exact hB ▸ hb.1
  · refine ⟨fun σ => y⁻¹ * (σ • y), (IsLocallyConstant.const y⁻¹).mul
      (L.lc_conjugator y), fun σ g => ?_⟩
    rw [geomIso_innerIso, geomIso_innerIso, inv_inv, smul_mul', smul_mul', smul_inv']
    group
  · obtain ⟨c, lc, hm, hc⟩ := h.inner M N
    refine ⟨c, lc, hm, fun σ g hg => ?_⟩
    rw [M.range_onPoints] at hg
    rw [geomIso_innerIso, geomIso_innerIso, inv_inv]
    exact hc σ g hg

end Langlands.Stabilization.TwistedElliptic
