import Langlands.Stabilization.TwistedElliptic.AdelicModelParameters

/-! # Adapted regular parameters for the local models of a central sequence -/

noncomputable section

open CategoryTheory AlgebraicGeometry Metric Filter Topology
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie Global.LocalModularCharacter AdelicPair

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] identityChartPointsTopology identityChartPointsTopologicalGroup
  chartLieKernelCommGroup chartLieKernelModule kernelAddCommMonoid

variable {F K : Type u} [Field F] [NontriviallyNormedField K] [Algebra F K]
  {B H : GroupScheme (Spec (CommRingCat.of F))} {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  {J I : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom B.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Z.toGrp.X.hom]
  [IsAffineHom J.X.hom] [IsAffineHom I.X.hom]
  {κ : Z.toGrp ⟶ B} {π : B ⟶ H}
  {j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj B}
  {i : I ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H}
  {n m d k e : ℕ}

private theorem split_model (h : CentralSequence κ π) (ht : IsTorus Z.toGrp)
    (hj : IsClosedSubgroup j) (hi : IsClosedSubgroup i)
    (hpre : LinearMap.range (modelLie j K) =
      (LinearMap.range (modelLie i K)).comap (targetMapLinear π K))
    (z : RegularParameters Z.toGrp K k) (u : RegularParameters J K e) (v : RegularParameters I K d) :
    ∃ L : ((Fin k → K) × (Fin d → K)) ≃ₗ[K] (Fin e → K),
      (∀ a, modelLie j K (u.tangent (L (a,0))) = targetMapLinear κ K (z.tangent a)) ∧
      (∀ b, targetMapLinear π K (modelLie j K (u.tangent (L (0,b)))) =
        modelLie i K (v.tangent b)) := by
  have := h.1.mono_overHom
  refine exists_adaptedParameters (targetMapLinear π K) ((targetMapLinear κ K).comp z.tangent.toLinearMap)
    ((modelLie j K).comp u.tangent.toLinearMap) ((modelLie i K).comp v.tangent.toLinearMap)
    (h.lie_surjective_algebra ht) ((targetMapLinear_injective κ K).comp z.tangent.injective)
    ((modelLie_injective (H := B) (E := K) hj).comp u.tangent.injective)
    ((modelLie_injective (H := H) (E := K) hi).comp v.tangent.injective) ?_ ?_
  · rw [LinearMap.range_comp_of_range_eq_top _ z.tangent.range]
    exact h.lie_exact_algebra
  · rw [LinearMap.range_comp_of_range_eq_top _ u.tangent.range,
      LinearMap.range_comp_of_range_eq_top _ v.tangent.range, hpre]

/-- Description of the two families of matrix tangents by ambient Lie vectors.
The source starts with fixed kernel vectors and ends with lifts of the target. -/
def AdaptedTangents (κ : Z.toGrp ⟶ B) (π : B ⟶ H)
    (i : I ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H)
    (ρ : MatrixRepresentation B (Fin n)) (τ : MatrixRepresentation H (Fin m))
    (z : RegularParameters Z.toGrp K k) (v : RegularParameters I K d)
    (X : Fin (k+d) → Matrix (Fin n) (Fin n) K) (Y : Fin d → Matrix (Fin m) (Fin m) K) : Prop :=
  ∃ x : Fin (k+d) → Additive (lieKernel B K),
    (∀ l, X l = ρ.kernelDifferential K (x l)) ∧
    (∀ a : Fin k, x (finSumFinEquiv (Sum.inl a)) = targetMapLinear κ K (z.tangent (Pi.single a 1))) ∧
    (∀ b : Fin d, targetMapLinear π K (x (finSumFinEquiv (Sum.inr b))) = modelLie i K (v.basis b)) ∧
    ∀ b, Y b = τ.kernelDifferential K (modelLie i K (v.basis b))

variable [IsAffine J.X.left] [IsAffine I.X.left] [IsAffine Z.toGrp.X.left]
  [CompleteSpace K] [CharZero K]
  {A C D : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group C] [TopologicalSpace C] [Group D]
  {S : Subgroup A} {T : Subgroup C}
  {M : A → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}

/-- Pass from the model tangent preimage to charts with actual slices, for any
realizations of the three groups respecting the indicated matrix maps. -/
theorem exists_adaptedModelCharts (h : CentralSequence κ π) (ht : IsTorus Z.toGrp)
    (hJ : IsConnectedReductive J) (hI : IsConnectedReductive I)
    (hj : IsClosedSubgroup j) (hi : IsClosedSubgroup i)
    (hpre : LinearMap.range (modelLie j K) =
      (LinearMap.range (modelLie i K)).comap (targetMapLinear π K))
    (z : RegularParameters Z.toGrp K k) (u : RegularParameters J K e) (v : RegularParameters I K d)
    (ρ : MatrixRepresentation B (Fin n)) (τ : MatrixRepresentation H (Fin m))
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (h1 : M 1 = 1) (hm : ∀ x y, M (x*y) = M x * M y)
    (h2 : N 1 = 1) (hn : ∀ x y, N (x*y) = N x * N y)
    (a : D →* A) (p : A →* C) (ha : Function.Injective a) (hker : ∀ t, p (a t) = 1)
    (g : S →ₜ* T) (hg : ∀ s, (g s).val = p s.val)
    (w : Lie.AffinePoints Z.toGrp K → D) (f : Lie.AffinePoints Z.toGrp K →ₜ* S)
    (hf : ∀ x, (f x).val = a (w x))
    (s : Lie.AffinePoints J K ≃ₜ* S) (t : Lie.AffinePoints I K ≃ₜ* T)
    (hs : ∀ x, M (s x).val = (ρ.affineMatrix (CommAlgCat.of F K) (modelMap K j x)).val)
    (ht' : ∀ x, N (t x).val = (τ.affineMatrix (CommAlgCat.of F K) (modelMap K i x)).val)
    (hw : ∀ x, M (f x).val = ((ρ.restrict κ).affineMatrix (CommAlgCat.of F K) x).val)
    (hp : ∀ x, N (g (s x)).val = ((τ.restrict π).affineMatrix (CommAlgCat.of F K) (modelMap K j x)).val) :
    ∃ (c : Chart S M (k+d)) (b : Chart T N d), c.gram.det ≠ 0 ∧ b.gram.det ≠ 0 ∧
      AdaptedTangents κ π i ρ τ z v c.tangent b.tangent ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSlice a p (Subtype.val '' (c.param '' ball 0 r))
        (Subtype.val '' (b.param '' ball 0 r)) ((w ∘ z.param) '' ball 0 r) := by
  obtain ⟨L,hL,hL'⟩ := split_model h ht hj hi hpre z u v
  obtain ⟨c,hc,hc₀,hc'⟩ := u.modelChart hJ hj ρ hρ s h1 hm hs
  obtain ⟨b,hb,_,hb'⟩ := v.modelChart hI hi τ hτ t h2 hn ht'
  have hz : ContinuousAt z.param 0 :=
    (continuousOn_iff_continuous_domRestrict.mpr z.chart.continuous).continuousAt
      (ball_mem_nhds _ z.positive)
  have hc₁ : ∃ A : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K,
      HasStrictFDerivAt (fun x => M (f (z.param x)).val) A 0 ∧
      ∀ x, A x = c.differential (L (x,0)) := by
    obtain ⟨A,hA,hA'⟩ := z.strict_representation (ρ.restrict κ)
    refine ⟨A, ?_, fun x => ?_⟩
    · simp_rw [hw]; exact hA
    · rw [hA', hc', hL, differential_restrict]
  have hb₁ : ∃ A : (Fin e → K) →L[K] Matrix (Fin m) (Fin m) K,
      HasStrictFDerivAt (fun x => N (g (c.param x)).val) A 0 ∧
      ∀ x, A (L (0,x)) = b.differential x := by
    obtain ⟨A,hA,hA'⟩ := u.strict_model (j := j) (τ.restrict π)
    refine ⟨A, ?_, fun x => ?_⟩
    · simp_rw [hc₀, hp]; exact hA
    · rw [hA', differential_restrict, hL', hb']
  obtain ⟨c',b',hcg,hbg,hd,hd',hsl⟩ := adaptedCharts a p ha hker g hg (w ∘ z.param)
    (fun x => f (z.param x)) (fun x => hf _) (by rw [z.origin, map_one])
    (f.continuous.continuousAt.comp hz) c b hc hb h1 hm L hc₁ hb₁
  refine ⟨c',b',hcg,hbg,?_,hsl⟩
  refine ⟨fun l => modelLie j K (u.tangent (L (splitParameters K k d (Pi.single l 1)))),
    fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · rw [← Chart.differential_single, hd, hc']
  · simp only [splitParameters_inl, hL]
  · simp only [splitParameters_inr, hL', RegularParameters.basis_apply]
  · rw [← Chart.differential_single, hd', hb', RegularParameters.basis_apply]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
