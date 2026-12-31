import Langlands.Stabilization.TwistedElliptic.TraceDensityKernelBlock
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonRegular

/-! # Comparing frames adapted to a common kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section Linear

variable {K E V W : Type*} [Field K] [CommRing E] [Algebra K E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  {k d r n m : ℕ}

/-- A family of tangent matrices is the evaluation of a linear map on
a specified frame after extension of scalars. -/
def InFrame (b : Module.Basis (Fin r) E V) (D : V →ₗ[E] Matrix (Fin n) (Fin n) E)
    (X : Fin r → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i, (algebraMap K E).mapMatrix (X i) = D (b i)

variable {b : Module.Basis (Fin r) E V} {a : Module.Basis (Fin r) E W}
  {D : V →ₗ[E] Matrix (Fin n) (Fin n) E} {D' : W →ₗ[E] Matrix (Fin n) (Fin n) E}
  {X Y : Fin r → Matrix (Fin n) (Fin n) K}

theorem InFrame.related (hx : InFrame b D X) (hy : InFrame a D' Y)
    (e : V ≃ₗ[E] W) (A : (Matrix (Fin n) (Fin n) E)ˣ)
    (he : ∀ x, A.val * D x * (A⁻¹).val = D' (e x)) :
    RelatedBy (a.toMatrix (b.map e)) X Y := by
  refine ⟨A, fun i => ?_⟩
  unfold InFrame at hx hy
  simp_rw [hx, hy, he]
  have h := congrArg D' (a.sum_repr (b.map e i))
  rw [map_sum] at h
  simp only [map_smul, Module.Basis.map_apply] at h
  exact h.symm

theorem InFrame.same_vector (hx : InFrame b D X) (hy : InFrame a D' Y)
    (e : V ≃ₗ[E] W) (A : (Matrix (Fin n) (Fin n) E)ˣ)
    (he : ∀ x, A.val * D x * (A⁻¹).val = D' (e x)) (hi : Function.Injective D') (i : Fin r)
    (h : A.val * (algebraMap K E).mapMatrix (X i) * (A⁻¹).val = (algebraMap K E).mapMatrix (Y i)) :
    e (b i) = a i := by
  rw [hx, hy, he] at h
  exact hi h

/-- Fixing the first block of a basis forces an invertible quotient block. -/
theorem kernelBlock_of_basis (b a : Module.Basis (Fin (k + d)) E W)
    (h : ∀ i : Fin k, b (finSumFinEquiv (Sum.inl i)) = a (finSumFinEquiv (Sum.inl i))) :
    ∃ (A : Matrix (Fin k) (Fin d) E) (T : Matrix (Fin d) (Fin d) E),
      a.toMatrix b = kernelBlock A T ∧ IsUnit T.det := by
  let M := a.toMatrix b
  let l : Fin k → Fin (k + d) := fun i => finSumFinEquiv (Sum.inl i)
  let r : Fin d → Fin (k + d) := fun i => finSumFinEquiv (Sum.inr i)
  have hl (i) (j : Fin k) : M i (l j) = (1 : Matrix (Fin (k + d)) (Fin (k + d)) E) i (l j) := by
    change a.toMatrix b i (finSumFinEquiv (Sum.inl j)) = _
    rw [Module.Basis.toMatrix_apply, h, ← Module.Basis.toMatrix_apply, Module.Basis.toMatrix_self]
  let A := M.submatrix l r
  let T := M.submatrix r r
  have hM : M = kernelBlock A T := by
    ext i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k + d)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k + d)).surjective j
    cases i <;> cases j <;> simp only [kernelBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · rw [hl]
      simp only [l, Matrix.one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    · rfl
    · rw [hl]
      simp only [l, Matrix.one_apply, Equiv.apply_eq_iff_eq, Sum.inr_ne_inl, ite_false,
        Matrix.zero_apply]
    · rfl
  let := Module.Basis.invertibleToMatrix a b
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible (a.toMatrix b))
  rw [hM, det_kernelBlock] at hu
  exact ⟨A, T, hM, hu⟩

/-- Compare two representations on each side in the same pair of frames.
The second representation on each side factors through the quotient. -/
theorem kernelBlock_of_frames
    {b : Module.Basis (Fin (k + d)) E V} {a : Module.Basis (Fin (k + d)) E W}
    {P : V →ₗ[E] Matrix (Fin m) (Fin m) E} {P' : W →ₗ[E] Matrix (Fin m) (Fin m) E}
    {X Y : Fin (k + d) → Matrix (Fin n) (Fin n) K}
    {U V' : Fin (k + d) → Matrix (Fin m) (Fin m) K}
    {Z W' : Fin d → Matrix (Fin m) (Fin m) K}
    (hx : InFrame b D X) (hy : InFrame a D' Y)
    (hu : InFrame b P U) (hv : InFrame a P' V')
    (e : V ≃ₗ[E] W) (A : (Matrix (Fin n) (Fin n) E)ˣ) (C : (Matrix (Fin m) (Fin m) E)ˣ)
    (he : ∀ x, A.val * D x * (A⁻¹).val = D' (e x))
    (he' : ∀ x, C.val * P x * (C⁻¹).val = P' (e x)) (hi : Function.Injective D')
    (hk : ∀ i : Fin k, A.val * (algebraMap K E).mapMatrix (X (finSumFinEquiv (Sum.inl i))) *
      (A⁻¹).val = (algebraMap K E).mapMatrix (Y (finSumFinEquiv (Sum.inl i))))
    (hz : ∀ i : Fin k, V' (finSumFinEquiv (Sum.inl i)) = 0)
    (ht : ∀ i : Fin d, U (finSumFinEquiv (Sum.inr i)) = Z i)
    (ht' : ∀ i : Fin d, V' (finSumFinEquiv (Sum.inr i)) = W' i) :
    ∃ (L : Matrix (Fin k) (Fin d) E) (T : Matrix (Fin d) (Fin d) E),
      IsUnit T.det ∧ RelatedBy (kernelBlock L T) X Y ∧ RelatedBy T Z W' := by
  have h (i : Fin k) : b.map e (finSumFinEquiv (Sum.inl i)) = a (finSumFinEquiv (Sum.inl i)) := by
    rw [Module.Basis.map_apply]
    exact hx.same_vector hy e A he hi _ (hk i)
  obtain ⟨L, T, hLT, hT⟩ := kernelBlock_of_basis _ _ h
  have h₁ := hx.related hy e A he
  have h₂ := hu.related hv e C he'
  rw [hLT] at h₁ h₂
  exact ⟨L, T, hT, h₁, by simpa only [ht, ht'] using h₂.quotient hz⟩

end Linear

section Regular

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {K : Type u} [NontriviallyNormedField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] {n r d : ℕ}
  {B : Type v} [Group B] [TopologicalSpace B] {S : Subgroup B}
  {M : B → Matrix (Fin n) (Fin n) K}
  {ρ : MatrixRepresentation G (Fin n)} {f : Lie.AffinePoints G K ≃ₜ* S}

local instance (priority := high) projectionAdditiveKernel {R : Type u} [CommRing R] [Algebra K R] :
    AddCommMonoid (Additive (lieKernel G R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

variable (c : RegularParameters G K r) (L : (Fin d → K) ≃ₗ[K] (Fin r → K))

/-- Tangent basis after changing the parameters by a map with derivative `L`. -/
def RegularParameters.frame : Module.Basis (Fin d) K (Additive (lieKernel G K)) :=
  (Pi.basisFun K (Fin d)).map (L.trans c.tangent)

omit [IsAffine G.X.left] in
theorem RegularParameters.frame_apply (i : Fin d) :
    c.frame L i = c.tangent (L (Pi.single i 1)) := by
  rw [frame, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]

variable [CompleteSpace K]

theorem RegularParameters.chartOf_differential (hf : Realizes f M ρ) (v : Fin r → K) :
    (c.chartOf ρ f M hf.2.2).differential v = ρ.kernelDifferential K (c.tangent v) := by
  rw [Chart.differential_eq_sum]
  simp_rw [chartOf_tangent]
  have hv : ∑ i, v i • Pi.single i (1 : K) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  let D : (Fin r → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (ρ.kernelDifferential K).comp c.tangent.toLinearMap
  change ∑ i, v i • D (Pi.single i 1) = D v
  conv_rhs => rw [← hv, map_sum]
  simp_rw [map_smul]

variable [LocallyOfFiniteType G.X.hom] (E : Type u) [CommRing E] [Algebra K E]

theorem RegularParameters.inFrame (hf : Realizes f M ρ) (t : Chart S M d)
    (ht : ∀ v, t.differential v = (c.chartOf ρ f M hf.2.2).differential (L v)) :
    InFrame (Lie.kernelBaseChangeBasis G E (c.frame L)) (ρ.kernelDifferential E) t.tangent := by
  intro i
  rw [← t.differential_single, ht, c.chartOf_differential hf, Lie.kernelBaseChangeBasis_apply,
    frame_apply]
  exact (ρ.tangentMatrix_naturality (Algebra.ofId K E) (c.tangent (L (Pi.single i 1))).toMul).symm

omit [LocallyOfFiniteType G.X.hom] in
theorem RegularParameters.gram_frame (hf : Realizes f M ρ) (t : Chart S M d)
    (ht : ∀ v, t.differential v = (c.chartOf ρ f M hf.2.2).differential (L v))
    (hρ : (tangentTrace ρ K).Nondegenerate) : t.gram.det ≠ 0 := by
  rw [← Chart.gramOf_tangent]
  have he : t.tangent = fun i => ρ.kernelDifferential K (c.frame L i) := by
    funext i
    rw [← t.differential_single, ht, c.chartOf_differential hf, frame_apply]
  rw [he]
  exact (tangentTrace_det_iff ρ K (c.frame L)).mp hρ

end Regular
end Langlands.Stabilization.TwistedElliptic.TraceDensity
