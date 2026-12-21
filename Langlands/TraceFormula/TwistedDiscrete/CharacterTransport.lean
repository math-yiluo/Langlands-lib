import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileFiniteness
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Representation.Archimedean.SmoothVectorEnvelopingAction

/-! # Infinitesimal characters under a smooth homomorphism with bijective tangent map -/

noncomputable section

open Langlands.Geometry.Manifold Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.Archimedean Langlands.Archimedean.SmoothVectorEnveloping
open Langlands.Algebra.LieEnvelopingEquiv
open scoped ContDiff Manifold TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace P M] [LieGroup 𝓘(ℝ,P) ∞ M]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : M →* H →L[ℂ] H)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ,R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ,R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ,R.lieAlgebra)
local notation "J" => 𝓘(ℝ,P)
local notation "V" => harishChandraSpace R π.toFrechet

variable (j : G →* M) (hj : ContMDiff 𝓘(ℝ,R.lieAlgebra) 𝓘(ℝ,P) ∞ j) (L : π.Space →L[ℂ] H)
  (hL : ∀ g x, L (π.action g x) = σ (j g) (L x))

omit [CompleteSpace P] in
include hj hL in
private theorem differential_compat (x : V) (hx : Langlands.Archimedean.IsSmoothVector J σ (L x.val))
    (X : R.lieAlgebra) :
    L (lieDerivativeFrechet R π.toFrechet X x.val) =
      lieDerivative J σ (groupHomTangent I J j (R.expChartLieEquiv X)) (L x.val) := by
  apply ext_inner_left ℂ
  intro y
  let f : StrongDual ℂ π.toFrechet.Space := (innerSL ℂ y).comp L
  have hv : x.val ∈ smoothVectorsFrechet R π.toFrechet := x.property.2
  have hc := R.groupDirectionalValue_eq_of_hasDerivAt_exp
    (orbitCoefficientFrechet R π.toFrechet f x.val) (fun Y Ys => Y :: Ys)
    (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f) X [] 1
  have he : orbitCoefficientFrechet R π.toFrechet f x.val [] =
      fun g => hilbertCoefficient σ y (L x.val) (j g) := by
    funext g
    change inner ℂ y (L (π.action g x.val)) = inner ℂ y (σ (j g) (L x.val))
    rw [hL]
  rw [he, groupDirectionalValue_comp_hom I J j hj _ (contMDiff_hilbertCoefficient σ y hx),
    groupDirectionalValue_hilbertCoefficient σ y hx, map_one] at hc
  simp only [orbitCoefficientFrechet, iteratedLieDerivativeFrechet, hilbertCoefficient,
    map_one, one_apply_eq_self, f, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hc
  exact hc.symm

variable [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) M] [FiniteDimensional ℝ P] [T2Space M]
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra J M))

include hj hL in
/-- The character on the ambient smooth vectors induces a character on a Harish-Chandra
module embedded there through a smooth homomorphism inducing a Lie algebra isomorphism. -/
theorem character_of_embedding (hb : Function.Bijective (groupHomTangent I J j))
    (hinj : Function.Injective L) (ν : Z →ₐ[ℂ] ℂ)
    (hv : ∀ x : V, L x.val ∈ smoothCharacterSpace P σ ν)
    (ρ : Representation ℂ R.maximalCompact V) (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hHC : IsHarishChandraModuleOf R π.toFrechet ρ dπ) :
    ∃ χ, HasSpecifiedInfinitesimalCharacter R dπ χ := by
  let D : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra J M :=
    { LinearEquiv.ofBijective (groupHomTangent I J j).toLinearMap hb with
      map_lie' := fun {X Y} => groupHomTangent_lie_of_separating I J j hj
        (eq_zero_of_forall_mvfderiv_eq_zero J 1) X Y }
  let e := R.expChartLieEquiv.trans D
  let F := enveloping (complex e)
  have hgen (c : ℂ) (X : R.lieAlgebra) : F (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] e X) := enveloping_generator (complex e) _
  have hsm (x : V) : L x.val ∈ Langlands.Archimedean.smoothVectors J σ := by
    obtain ⟨v,hv',_⟩ := (mem_smoothCharacterSpace σ ν _).mp (hv x)
    exact hv' ▸ v.property
  let b : V →ₗ[ℂ] Langlands.Archimedean.smoothVectors J σ :=
    (L.toLinearMap.comp (V).subtype).codRestrict _ hsm
  have hcomp (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (x : V) :
      b (UniversalEnvelopingAlgebra.lift ℂ dπ z x) =
        SmoothVectorManifold.envelopingAction J σ (F z) (b x) := by
    induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing x with
    | algebraMap c =>
      simp only [AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    | «ι» Y =>
      revert x
      induction Y using TensorProduct.inductionOn with
      | tmul c X =>
        intro x
        apply Subtype.ext
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, hgen, SmoothVectorManifold.envelopingAction_ι_tmul]
        have hcx : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hcx, map_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul]
        apply congrArg (c • ·)
        change L (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x).val = _
        rw [hHC.2.1]
        exact differential_compat R π σ j hj L hL x (hsm x) X
      | add Y Y' h h' =>
        intro x
        simp only [map_add, LinearMap.add_apply, h, h']
    | mul z z' h h' => simp only [map_mul, Module.End.mul_apply, h, h']
    | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  refine ⟨ν.comp (center F).toAlgHom,fun z => LinearMap.ext fun x => ?_⟩
  obtain ⟨v,hv',hchar⟩ := (mem_smoothCharacterSpace σ ν _).mp (hv x)
  have heq : v = b x := Subtype.ext hv'
  subst v
  apply Subtype.ext
  apply hinj
  rw [Module.algebraMap_end_apply, Submodule.coe_smul, map_smul]
  exact (congrArg Subtype.val (hcomp z.val x)).trans (hchar (center F z))

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
