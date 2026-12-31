import Langlands.Stabilization.TwistedElliptic.AdelicRefinementLie
import Langlands.Stabilization.TwistedElliptic.TraceDensityAdaptedCharts
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonRegular

/-! # Regular parameters and matrix differentials for local models -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie Global.LocalModularCharacter AdelicPair

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {F K : Type u} [Field F] [NontriviallyNormedField K] [Algebra F K]
  {H G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] {n d : ℕ}

theorem differential_restrict (i : G ⟶ H) (ρ : MatrixRepresentation H (Fin n))
    (x : Additive (lieKernel G K)) :
    (ρ.restrict i).kernelDifferential K x = ρ.kernelDifferential K (targetMapLinear i K x) :=
  ρ.tangentMatrix_restrict i x.toMul

/-- Assemble strict entrywise derivatives into the matrix differential. -/
theorem RegularParameters.strict_representation [IsAffine G.X.left] [CompleteSpace K]
    (c : RegularParameters G K d) (ρ : MatrixRepresentation G (Fin n)) :
    ∃ D : (Fin d → K) →L[K] Matrix (Fin n) (Fin n) K,
      HasStrictFDerivAt (fun v => (ρ.affineMatrix (CommAlgCat.of F K) (c.param v)).val) D 0 ∧
      ∀ v, D v = ρ.kernelDifferential K (c.tangent v) := by
  choose A hA h using c.strict_matrix ρ
  let P := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (A i)
  let L : (Fin n → Fin n → K) →L[K] Matrix (Fin n) (Fin n) K :=
    (Matrix.ofLinearEquiv K).toLinearMap.toContinuousLinearMap
  have hd : HasStrictFDerivAt (fun x i j => (ρ.affineMatrix (CommAlgCat.of F K)
      (c.param x)).val i j) P 0 :=
    hasStrictFDerivAt_pi.mpr fun i => hasStrictFDerivAt_pi.mpr (hA i)
  refine ⟨L.comp P, L.hasStrictFDerivAt.comp 0 hd, fun v => ?_⟩
  ext i j
  exact h i j v

variable {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom]
  {j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H}

local notation "b" => algebraBaseMap F K

local instance affinePull (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap F K))
  infer_instance

theorem differential_model (ρ : MatrixRepresentation H (Fin n))
    (x : Additive (lieKernel J K)) :
    ((ρ.pullAlong b).restrict j).kernelDifferential K x =
      ρ.kernelDifferential K (modelLie j K x) := by
  rw [differential_restrict, MatrixRepresentation.kernelDifferential_pullAlong]
  rfl

variable [IsAffine J.X.left] [CompleteSpace K]

theorem RegularParameters.strict_model (c : RegularParameters J K d)
    (ρ : MatrixRepresentation H (Fin n)) :
    ∃ D : (Fin d → K) →L[K] Matrix (Fin n) (Fin n) K,
      HasStrictFDerivAt (fun v => (ρ.affineMatrix (CommAlgCat.of F K)
        (modelMap K j (c.param v))).val) D 0 ∧
      ∀ v, D v = ρ.kernelDifferential K (modelLie j K (c.tangent v)) := by
  obtain ⟨D,hD,h⟩ := c.strict_representation ((ρ.pullAlong b).restrict j)
  refine ⟨D, ?_, fun v => (h v).trans (differential_model ρ _)⟩
  convert! hD using 1
  funext v
  exact congrArg Units.val (modelMap_matrix K j ρ (c.param v))

/-- A closed ambient representation evaluated on the model gives a chart
whose differential factors through the model's embedding in the ambient Lie algebra. -/
theorem RegularParameters.modelChart [CharZero K] {B : Type v} [Group B] [TopologicalSpace B]
    {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
    (c : RegularParameters J K d) (hJ : IsConnectedReductive J) (hj : IsClosedSubgroup j)
    (ρ : MatrixRepresentation H (Fin n)) (hρ : IsClosedSubgroup ρ)
    (f : Lie.AffinePoints J K ≃ₜ* S) (h1 : M 1 = 1) (hm : ∀ x y, M (x*y) = M x * M y)
    (hf : ∀ x, M (f x).val = (ρ.affineMatrix (CommAlgCat.of F K) (modelMap K j x)).val) :
    ∃ a : Chart S M d, a.gram.det ≠ 0 ∧ (∀ v, a.param v = f (c.param v)) ∧
      ∀ v, a.differential v = ρ.kernelDifferential K (modelLie j K (c.tangent v)) := by
  let τ := (ρ.pullAlong b).restrict j
  have hτ : IsClosedSubgroup τ := hj.comp (ρ.isClosedSubgroup_baseChange _ hρ)
  have hr : Realizes f M τ := ⟨h1,hm,fun x => (hf x).trans (congrArg Units.val
    (modelMap_matrix K j ρ x))⟩
  refine ⟨c.chartOf τ f M hr.2.2, hr.gram_ne_zero c
    (tangentTrace_nondegenerate τ K hJ hτ), fun _ => rfl, fun v => ?_⟩
  rw [← differential_model]
  ext i l
  exact (c.strict_matrix τ i l).choose_spec.2 _

end Langlands.Stabilization.TwistedElliptic.TraceDensity
