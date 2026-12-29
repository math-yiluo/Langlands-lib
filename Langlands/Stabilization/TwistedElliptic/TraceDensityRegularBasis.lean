import Langlands.Stabilization.TwistedElliptic.TraceDensityRegularMatrix
import Langlands.Stabilization.TwistedElliptic.TraceDensityGram
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan

/-! # Comparison of regular parameter bases after scalar extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.RegularParameters

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {K : Type u} [NontriviallyNormedField K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {n d m : ℕ}

local instance (priority := high) additiveKernel {R : Type u} [CommRing R] [Algebra K R] :
    AddCommMonoid (Additive (lieKernel G R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

variable (c : RegularParameters G K d)

/-- The tangent basis of a regular parameter system at the identity. -/
def basis : Module.Basis (Fin d) K (Additive (lieKernel G K)) :=
  (Pi.basisFun K (Fin d)).map c.tangent

theorem basis_apply (i : Fin d) : c.basis i = c.tangent (Pi.single i 1) := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {E : Type u} [CommRing E] [Algebra K E]

theorem dim_eq [Nontrivial E] (c : RegularParameters G K d) (a : RegularParameters H K m)
    (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)) : d = m := by
  have h := e.finrank_eq
  rwa [Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis G E c.basis),
    Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis H E a.basis),
    Fintype.card_fin, Fintype.card_fin] at h

variable (a : RegularParameters H K d)

/-- Columns of the transported basis in the second parameter system. -/
def comparison (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)) :
    Matrix (Fin d) (Fin d) E :=
  (Lie.kernelBaseChangeBasis H E a.basis).toMatrix
    ((Lie.kernelBaseChangeBasis G E c.basis).map e)

theorem comparison_det_ne_zero [Nontrivial E] (e :
    Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)) :
    (c.comparison a e).det ≠ 0 := by
  have h := congrArg Matrix.det (Module.Basis.toMatrix_mul_toMatrix_flip
    (Lie.kernelBaseChangeBasis H E a.basis) ((Lie.kernelBaseChangeBasis G E c.basis).map e))
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  unfold comparison at hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

variable [IsAffine G.X.left] [IsAffine H.X.left]
  {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {S : Subgroup B} {T : Subgroup C}
  (ρ : MatrixRepresentation G (Fin n)) (τ : MatrixRepresentation H (Fin n))
  (f : Lie.AffinePoints G K ≃ₜ* S) (g : Lie.AffinePoints H K ≃ₜ* T)
  (M : B → Matrix (Fin n) (Fin n) K) (N : C → Matrix (Fin n) (Fin n) K)

omit [LocallyOfFiniteType H.X.hom] in
theorem map_tangent (hf : ∀ x, M (f x).val = (ρ.affineMatrix (CommAlgCat.of K K) x).val)
    (i : Fin d) :
    (algebraMap K E).mapMatrix ((c.chartOf ρ f M hf).tangent i) =
      ρ.kernelDifferential E (Lie.kernelBaseChangeBasis G E c.basis i) := by
  rw [chartOf_tangent, Lie.kernelBaseChangeBasis_apply, basis_apply]
  exact (ρ.tangentMatrix_naturality (Algebra.ofId K E) (c.tangent (Pi.single i 1)).toMul).symm

theorem relatedBy_chartOf (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E))
    (hf : ∀ x, M (f x).val = (ρ.affineMatrix (CommAlgCat.of K K) x).val)
    (hg : ∀ x, N (g x).val = (τ.affineMatrix (CommAlgCat.of K K) x).val)
    (A : (Matrix (Fin n) (Fin n) E)ˣ)
    (he : ∀ x, A.val * ρ.kernelDifferential E x * (A⁻¹).val = τ.kernelDifferential E (e x)) :
    RelatedBy (c.comparison a e) (c.chartOf ρ f M hf).tangent (a.chartOf τ g N hg).tangent := by
  refine ⟨A, fun i => ?_⟩
  simp_rw [map_tangent, he]
  let b := Lie.kernelBaseChangeBasis H E a.basis
  let z := (Lie.kernelBaseChangeBasis G E c.basis).map e
  have h := congrArg (τ.kernelDifferential E) (b.sum_repr (z i))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

end Langlands.Stabilization.TwistedElliptic.TraceDensity.RegularParameters
