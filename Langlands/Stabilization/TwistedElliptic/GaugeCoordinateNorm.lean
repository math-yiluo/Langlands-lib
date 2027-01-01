import Langlands.Stabilization.TwistedElliptic.RationalGaugeChange
import Langlands.GroupScheme.IntegralModel.ArithmeticCongruenceTests

/-! # Sup norms in coordinates of a rational integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d m : ℕ} {F : Type u} [Field F] [NumberField F]

local instance gaugeFiniteNormed (v : FinitePlace F) : NontriviallyNormedField (FiniteCompletion F v) :=
  Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))

private theorem norm_mulVec_le {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {P : Matrix (Fin m) (Fin d) K} (hP : ∀ i j, ‖P i j‖ ≤ 1) (x : Fin d → K) :
    ‖P *ᵥ x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  change ‖∑ j, P i j * x j‖ ≤ ‖x‖
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP i j)).trans (norm_le_pi_norm x j)

private theorem eventually_norm_entries_le (P : Matrix (Fin m) (Fin d) F) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ i j,
      ‖P.map (algebraMap F (FiniteCompletion F v)) i j‖ ≤ 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [(diagonal F (P i j)).2.property] with v hv
  exact Valued.toNormedField.norm_le_one_iff.mpr
    ((IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ F v).mp hv)

omit [NumberField F] in
private theorem split_norm {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [Algebra F K] (f : (Fin d → F) →ₗ[F] (Fin m → F)) (g : (Fin m → F) →ₗ[F] (Fin d → F))
    (hg : g.comp f = LinearMap.id)
    (hf : ∀ i j, ‖(LinearMap.toMatrix' f).map (algebraMap F K) i j‖ ≤ 1)
    (hg' : ∀ i j, ‖(LinearMap.toMatrix' g).map (algebraMap F K) i j‖ ≤ 1)
    (x : Fin d → K) :
    ‖(LinearMap.toMatrix' f).map (algebraMap F K) *ᵥ x‖ = ‖x‖ := by
  refine le_antisymm (norm_mulVec_le (P := (LinearMap.toMatrix' f).map (algebraMap F K)) hf x) ?_
  have h := norm_mulVec_le (P := (LinearMap.toMatrix' g).map (algebraMap F K)) hg'
    ((LinearMap.toMatrix' f).map (algebraMap F K) *ᵥ x)
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := algebraMap F K),
    ← LinearMap.toMatrix'_comp g f, hg, LinearMap.toMatrix'_id,
    Matrix.map_one _ (map_zero (algebraMap F K)) (map_one (algebraMap F K)), Matrix.one_mulVec] at h
  exact h

private theorem eventually_split_norm (f : (Fin d → F) →ₗ[F] (Fin m → F))
    (hinj : Function.Injective f) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ x : Fin d → FiniteCompletion F v,
      ‖(LinearMap.toMatrix' f).map (algebraMap F (FiniteCompletion F v)) *ᵥ x‖ = ‖x‖ := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  filter_upwards [eventually_norm_entries_le (LinearMap.toMatrix' f),
    eventually_norm_entries_le (LinearMap.toMatrix' g)] with v hf hg' x
  exact split_norm (K := FiniteCompletion F v) f g hg hf hg' x

private theorem norm_of_derivative {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {f : (Fin d → K) → (Fin m → K)} {D : (Fin d → K) →L[K] (Fin m → K)}
    (hd : HasFDerivAt f D 0) (hn : ∀ x, ‖D x‖ = ‖x‖) :
    ∀ᶠ x in 𝓝 0, ‖f x - f 0‖ = ‖x‖ := by
  filter_upwards [hd.isLittleO.def (show (0 : ℝ) < 1/2 by norm_num)] with x hx
  by_cases h : x = 0
  · simp [h]
  simp only [sub_zero] at hx
  have he : ‖f x - f 0 + -D x‖ < max ‖f x - f 0‖ ‖-D x‖ := by
    rw [← sub_eq_add_neg, norm_neg, hn]
    exact lt_of_lt_of_le (hx.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h)
      (by norm_num))) (le_max_right _ _)
  simpa only [norm_neg, hn] using IsUltrametricDist.norm_eq_of_add_norm_lt_max he

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (M : IntegralModel R F G)

private instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

/-- Near the origin the sup norm of the displacement in the original integral
coordinates equals the parameter norm at all but finitely many finite places. -/
theorem eventually_norm_modelCoordinates (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤)
    (b : Module.Basis (Fin d) F (Additive (lieKernel G F))) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ a : RegularParameters G (FiniteCompletion F v) d,
      (∀ i, a.tangent (Pi.single i 1) = Lie.kernelBaseChangeBasis G (FiniteCompletion F v) b i) →
      ∀ᶠ x in 𝓝 0, ‖fun j => familyValue G a.param (M.genericCoordinate (c j)) x -
        familyValue G a.param (M.genericCoordinate (c j)) 0‖ = ‖x‖ := by
  let f := (kernelCoordinateMap G (K := F) (M.genericCoordinate ∘ c)).comp
    b.equivFun.symm.toLinearMap
  have hinj : Function.Injective f :=
    (M.genericCoordinate_tangent_injective c hc).comp b.equivFun.symm.injective
  filter_upwards [eventually_split_norm f hinj] with v hv a ha
  let K := FiniteCompletion F v
  choose D hd hD using fun j => a.strict (M.genericCoordinate (c j))
  let T : (Fin d → K) →L[K] (Fin m → K) := ContinuousLinearMap.pi D
  have hT : HasFDerivAt (fun x j => familyValue G a.param (M.genericCoordinate (c j)) x) T 0 :=
    hasFDerivAt_pi.mpr fun j => (hd j).hasFDerivAt
  have e : LinearMap.toMatrix' T.toLinearMap = (LinearMap.toMatrix' f).map (algebraMap F K) := by
    apply Matrix.ext
    intro j i
    rw [LinearMap.toMatrix'_apply, Matrix.map_apply, LinearMap.toMatrix'_apply]
    change D j (Pi.single i 1) = algebraMap F K
      (kernelCoordinateMap G (K := F) (M.genericCoordinate ∘ c)
        (b.equivFun.symm (Pi.single i 1)) j)
    rw [hD j, ha i, Basis.equivFun_symm_single, kernelCoordinateMap_apply]
    exact M.genericCoordinate_tangent_baseChange b i K (c j)
  refine norm_of_derivative hT fun x => ?_
  have h := hv x
  rw [← e, LinearMap.toMatrix'_mulVec] at h
  exact h

end Langlands.Stabilization.TwistedElliptic.TraceDensity
