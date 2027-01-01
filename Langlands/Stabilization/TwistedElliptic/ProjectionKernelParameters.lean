import Langlands.Stabilization.TwistedElliptic.ProjectionRestriction
import Langlands.Stabilization.TwistedElliptic.ProjectionChartPair
import Langlands.GroupScheme.Lie.AdjointDominance

/-! # Regular parameters on the kernel of a restricted projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter Metric
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

namespace RegularParameters

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {K : Type u} [NontriviallyNormedField K]
  [Algebra F K] {k n : ℕ} (u : RegularParameters G K k)
  (ρ : MatrixRepresentation G (Fin n))

theorem continuousAt_origin : ContinuousAt u.param 0 := by
  have h : ContinuousOn u.param (ball 0 u.radius) :=
    continuousOn_iff_continuous_domRestrict.mpr u.chart.continuous
  exact h.continuousAt (ball_mem_nhds _ u.positive)

theorem image_ball_nhds (r : ℝ) (hr : 0 < r) : u.param '' ball 0 r ∈ 𝓝 1 := by
  have h := u.chart.isOpenMap (Subtype.val ⁻¹' ball 0 r) (isOpen_ball.preimage continuous_subtype_val)
  exact mem_of_superset (h.mem_nhds ⟨⟨0, mem_ball_self u.positive⟩, mem_ball_self hr, u.origin⟩)
    (fun _ ⟨x, hx, he⟩ => ⟨x.val, hx, he⟩)

variable [CompleteSpace K] [IsAffine G.X.left]

local instance (priority := high) regularAdditiveKernel : AddCommMonoid (Additive (lieKernel G K)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

/-- The entrywise derivatives of a regular parametrization in one matrix representation. -/
def matrixDerivative : ChartDerivative K k n :=
  (Matrix.ofLinearEquiv K).toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => (u.strict_matrix ρ i j).choose)

theorem matrixDerivative_apply (v : Fin k → K) :
    u.matrixDerivative ρ v = ρ.kernelDifferential K (u.tangent v) := by
  ext i j
  exact (u.strict_matrix ρ i j).choose_spec.2 v

theorem strict_matrixDerivative : HasStrictFDerivAt
    (fun v => (ρ.affineMatrix (CommAlgCat.of F K) (u.param v)).val) (u.matrixDerivative ρ) 0 := by
  let D : (Fin k → K) →L[K] (Fin n → Fin n → K) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => (u.strict_matrix ρ i j).choose
  have h : HasStrictFDerivAt (fun v i j => (ρ.affineMatrix (CommAlgCat.of F K) (u.param v)).val i j)
      D 0 := hasStrictFDerivAt_pi.mpr fun i => hasStrictFDerivAt_pi.mpr fun j =>
    (u.strict_matrix ρ i j).choose_spec.1
  let L : (Fin n → Fin n → K) →L[K] Matrix (Fin n) (Fin n) K :=
    (Matrix.ofLinearEquiv K).toLinearMap.toContinuousLinearMap
  exact L.hasStrictFDerivAt.comp 0 h

theorem matrixDerivative_injective (hρ : Mono ρ.hom.hom) : Function.Injective (u.matrixDerivative ρ) := by
  intro v w h
  rw [u.matrixDerivative_apply, u.matrixDerivative_apply] at h
  exact u.tangent.injective (Lie.kernelDifferential_injective ρ hρ h)

variable {X Y B C : Type*} [Group X] [Group Y] [Group B] [Group C]
  [TopologicalSpace B] [TopologicalSpace C] [IsTopologicalGroup B] {S : Subgroup B} {T : Subgroup C}
  {i : Lie.AffinePoints G K →* X} {π : X →* Y} {a : S →* X} {b : T →* Y}
  {r m : ℕ} {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}
  {P : B → Matrix (Fin m) (Fin m) K}

theorem exists_projectionPair (f : RestrictedProjection i π a b)
    (c : Chart S M r) (p : Chart S P r) (hρ : Mono ρ.hom.hom)
    (he : ∀ t, M (f.incl t).val = (ρ.affineMatrix (CommAlgCat.of F K) t).val)
    (hc : c.RegularGram) (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hp : p.param = c.param) (hn : ∀ x : S, P x.val = N (f.proj x).val) :
    ∃ d, Nonempty (ProjectionChartPair c p N f.proj (fun v => f.incl (u.param v))
      (u.matrixDerivative ρ) d) := by
  apply ProjectionChartPair.exists_pair (f.parameters u.origin u.image_ball_nhds)
    (f.embedding.continuous.continuousAt.comp u.continuousAt_origin) _
    (u.matrixDerivative_injective ρ hρ) hc h1 hm hp hn
  simp_rw [he]
  exact u.strict_matrixDerivative ρ

end RegularParameters

end Langlands.Stabilization.TwistedElliptic.TraceDensity
