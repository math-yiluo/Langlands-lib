import Langlands.TraceFormula.Ordinary.SmoothCompactRows
import Langlands.Stabilization.Global.HeckeAdaptedFrame

/-! # Adapted Casimirs for ordinary radii in cocharacter coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.CompactIwasawa

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe w

/-- A real change of coordinates preserves the positivity condition on the
inverse Cartan form. Only one inclusion between real spans is needed. -/
theorem CartanFrame.nonnegative_of_realSpan {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (C : CartanFrame L) {m : ℕ} (b : Module.Basis (Fin m) ℂ C.H)
    (h : ∀ i, b i ∈ Submodule.span ℝ (Set.range C.basis))
    (B : CartanCasimir C.H) (hp : B.Nonnegative b) : B.Nonnegative C.basis := by
  intro f hf
  apply hp f
  intro i
  have he : ∀ x ∈ Submodule.span ℝ (Set.range C.basis), (f x).im = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hf j
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx =>
      change ((f.restrictScalars ℝ) (r • x)).im = 0
      rw [map_smul, Complex.smul_im, LinearMap.restrictScalars_apply, hx, smul_zero]
  exact he _ (h i)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}

/-- The real form of the Cartan defining the radius contains a basis of
cocharacter directions. The orthonormal basis itself can be nonintegral. -/
def HasCocharacterBasis (C : ArchCartanFrame F G hs) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ C.H),
    (∀ i, b i ∈ Submodule.span ℝ (Set.range C.basis)) ∧
    ∀ i v, IsCocharacterDirection (G := G) v (complexifiedTangentCoordinates F hs (b i).val v)

theorem HasCocharacterBasis.of_basis (C : ArchCartanFrame F G hs) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (∀ i v, IsCocharacterDirection (G := G) v (complexifiedTangentCoordinates F hs
      (C.basis i).val v)) → HasCocharacterBasis C := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro h
  exact ⟨C.n, C.basis, fun i => Submodule.subset_span (Set.mem_range_self i), h⟩

/-- Choose the signed frame by a closed representation of the group. The
frame works for every spectral radius and every test function. -/
theorem HasCocharacterBasis.exists_adapted {C : ArchCartanFrame F G hs}
    (hC : HasCocharacterBasis C) (hG : IsConnectedReductive G)
    {K : Subgroup (InfiniteAdelicGroupPoints F G)} (hK : IsMaximalCompact K) :
    ∃ (n : ℕ) (Z : Fin n → smoothModel F d) (J : Finset (Fin n)),
      AdaptedFrame hs K Z J ∧ HasRadiusCasimir C Z J := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F d))
  let D : AdelicTwist F G := ⟨d, hs, 1, 1, continuous_const, fun _ _ => rfl, K, hK.1⟩
  let T := D.traceFrame hG hK
  obtain ⟨m, b, hr, hb⟩ := hC
  obtain ⟨B, he, hp⟩ := T.trace.hasCartanCasimir C.H m b C.split hb
  exact ⟨T.m, T.Z, T.J, T.adapted, B, he, C.nonnegative_of_realSpan b hr B hp⟩

namespace DiscreteComponent

variable (D : DiscreteComponent.{w} F G)

theorem finiteProfiles_of_cocharacters (hC : HasCocharacterBasis D.data.frame)
    (hK : IsMaximalCompact D.A.D.K) (hr : CanonicalDiscreteTraceClass D.data.induction.hG)
    (hp : D.CompactInducingTests) (t : ℝ) : D.FiniteProfiles t := by
  obtain ⟨_, _, _, hZ, hB⟩ := hC.exists_adapted D.data.induction.hG hK
  exact D.finiteProfiles_of_tests hZ hB hr hp t

theorem estimated_of_cocharacters (hC : HasCocharacterBasis D.data.frame)
    (hK : IsMaximalCompact D.A.D.K) (hr : CanonicalDiscreteTraceClass D.data.induction.hG)
    (hp : D.CompactInducingTests) (t : ℝ) (g : D.A.D.normOne) : D.Estimated t g :=
  D.estimated_of_finiteProfiles t (D.finiteProfiles_of_cocharacters hC hK hr hp t) g

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
