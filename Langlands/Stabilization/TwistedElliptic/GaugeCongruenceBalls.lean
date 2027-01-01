import Langlands.Stabilization.TwistedElliptic.GaugeCoordinateNorm
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof

/-! # Parameter balls and deep congruence subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.GaloisPointComparison Global LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

local instance (priority := high) gaugeBallRealTopology : TopologicalSpace ℝ := inferInstance

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable {d m : ℕ} {R F A K : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] (M : IntegralModel R F G)
  [CommRing A] [IsDomain A] [IsLocalRing A] [NontriviallyNormedField K]
  [Algebra R A] [Algebra A K] [IsFractionRing A K]
  [Algebra F K] [Algebra R K] [IsScalarTower R A K] [IsScalarTower R F K]

private instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

omit [IsAffine G.X.left] in
private theorem RegularParameters.isOpen_small_image (a : RegularParameters G K d)
    {r : ℝ} (hr : r ≤ a.radius) : IsOpen (a.param '' ball 0 r) := by
  have h := a.chart.isOpenMap (Subtype.val ⁻¹' ball 0 r) (isOpen_ball.preimage continuous_subtype_val)
  convert h using 1
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, ball_subset_ball hr hx⟩, hx, he⟩,
    fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] in
private theorem reduction_iff_norm (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (hm : ∀ x : A, x ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ↔ ‖algebraMap A K x‖ < r)
    (s : (M.baseChange A K).integralSections) :
    (M.baseChange A K).reductionAt n.succPNat s = 1 ↔
      ‖fun j => G.affinePointEvaluation (CommAlgCat.of F K)
        ((M.baseChange A K).coefficientPointMap F K s) (M.genericCoordinate (c j)) -
        G.affinePointEvaluation (CommAlgCat.of F K) 1 (M.genericCoordinate (c j))‖ < r := by
  rw [← map_one ((M.baseChange A K).reductionAt n.succPNat),
    M.reductionAt_eq_iff_original_coordinates A K c hc, pi_norm_lt_iff hr]
  refine forall_congr' fun j => ?_
  rw [← map_one ((M.baseChange A K).coefficientPointMap F K),
    M.evaluation_original_coordinates, M.evaluation_original_coordinates, ← map_sub]
  exact hm _

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CompactSpace A] [IsNoetherianRing A]

/-- The coordinate norm test identifies actual images of sufficiently small balls,
including every point of the corresponding congruence subgroup. -/
theorem eventually_image_eq_congruence (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) (a : RegularParameters G K d)
    (hn : ∀ᶠ x in 𝓝 0, ‖fun j => familyValue G a.param (M.genericCoordinate (c j)) x -
      familyValue G a.param (M.genericCoordinate (c j)) 0‖ = ‖x‖)
    (r : ℕ → ℝ) (ht : Tendsto r atTop (𝓝[>] 0)) (hp : ∀ n, 0 < r n)
    (hm : ∀ (n : ℕ) (x : A), x ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ↔
      ‖algebraMap A K x‖ < r n)
    (hAK : Continuous (algebraMap A K))
    (ho : IsOpen ((M.baseChange A K).coefficientIntegralPoints F K : Set (Lie.AffinePoints G K))) :
    ∀ᶠ n : ℕ in atTop, IsOpen (a.param '' ball 0 (r n)) ∧
      a.param '' ball 0 (r n) = baseChangeCoeffEquiv F K G ''
        ((M.baseChange A K).congruenceSubgroupAt n.succPNat : Set _) := by
  let B := M.baseChange A K
  let U := B.coefficientIntegralPoints F K
  have h0 : ContinuousAt a.param 0 :=
    (continuousOn_iff_continuous_domRestrict.mpr a.chart.continuous).continuousAt
      (ball_mem_nhds _ a.positive)
  have hU : ∀ᶠ x in 𝓝 0, a.param x ∈ U :=
    h0.preimage_mem_nhds (ho.mem_nhds (a.origin.symm ▸ U.one_mem))
  have hnear : ∀ᶠ x in 𝓝 0, (x ∈ ball 0 a.radius) ∧ a.param x ∈ U ∧
      ∀ s : B.integralSections, B.coefficientPointMap F K s = a.param x → ∀ n : ℕ,
        B.reductionAt n.succPNat s = 1 ↔ x ∈ ball 0 (r n) := by
    filter_upwards [ball_mem_nhds (0 : Fin d → K) a.positive, hU, hn] with x hx hu hnorm
    refine ⟨hx, hu, fun s hs n => ?_⟩
    rw [reduction_iff_norm M c hc n _ (hp n) (hm n) s, hs, mem_ball, dist_zero_right]
    simp only [familyValue, a.origin] at hnorm
    rw [hnorm]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min a.radius δ
  have he : 0 < ε := lt_min a.positive hδ
  have hsmall : ∀ x ∈ ball (0 : Fin d → K) ε, _ := fun x hx =>
    hsub (ball_subset_ball (min_le_right _ _) hx)
  let e := baseChangeCoeffEquiv F K G
  have hgen : IsAffine (baseChanged F K G).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F K G)) :=
    rationalPointTopology K (baseChanged F K G).X
  have himg : a.param '' ball 0 ε ∈ 𝓝 1 :=
    (a.isOpen_small_image (min_le_left _ _)).mem_nhds ⟨0, mem_ball_self he, a.origin⟩
  have hpre := (isHomeomorph_baseChangeCoeffEquiv F K G).continuous.continuousAt.preimage_mem_nhds
    (show a.param '' ball 0 ε ∈ 𝓝 (e 1) by rw [map_one]; exact himg)
  obtain ⟨l, hl⟩ := B.congruenceSubgroupAt_cofinal hAK _ hpre
  filter_upwards [eventually_ge_atTop (l : ℕ), ht.mono_right nhdsWithin_le_nhds |>.eventually
    (gt_mem_nhds he)] with n hn' hr
  refine ⟨a.isOpen_small_image (hr.le.trans (min_le_left _ _)), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨s, hs⟩, htest⟩ := hsmall x (ball_subset_ball hr.le hx)
    exact ⟨B.integralPointMap s, ⟨s, (htest s hs n).mpr hx, rfl⟩, hs⟩
  · rintro _ ⟨g, hg, rfl⟩
    have hle : l ≤ n.succPNat := hn'.trans (Nat.le_succ n)
    obtain ⟨x, hx, heq⟩ := hl (B.congruenceSubgroupAt_antitone hle hg)
    obtain ⟨s, hs, rfl⟩ := hg
    exact ⟨x, ((hsmall x hx).2.2 s heq.symm n).mp hs, heq⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity
