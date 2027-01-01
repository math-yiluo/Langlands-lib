import Langlands.Stabilization.TwistedElliptic.ProjectionKernelParameters

/-! # Simultaneous tangent comparison for the adapted charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {F : Type u} [Field F] {K : Type u} [NontriviallyNormedField K] [Algebra F K]
  {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom U.X.hom]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {E : Type u} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
  {k d r n m : ℕ}

local instance (priority := high) comparisonKernel {R : Type u} [Field R]
    {J : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom J.X.hom]
    {L : Type u} [CommRing L] [Algebra R L] : AddCommMonoid (Additive (lieKernel J L)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

/-- A single isomorphism compares the source representations and the two
pullbacks. The first conjugation also intertwines the kernel representations. -/
structure ProjectionIntertwining (E : Type u) [Field E] [Algebra K E] [Algebra F E]
    (ρ : MatrixRepresentation G (Fin n)) (τ : MatrixRepresentation H (Fin n))
    (σ : MatrixRepresentation G (Fin m)) (π : MatrixRepresentation H (Fin m))
    (ξ ζ : MatrixRepresentation U (Fin n)) where
  equiv : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)
  A : (Matrix (Fin n) (Fin n) E)ˣ
  C : (Matrix (Fin m) (Fin m) E)ˣ
  source : ∀ x, A.val * ρ.kernelDifferential E x * (A⁻¹).val = τ.kernelDifferential E (equiv x)
  pulled : ∀ x, C.val * σ.kernelDifferential E x * (C⁻¹).val = π.kernelDifferential E (equiv x)
  kernel : ∀ x, A.val * ξ.kernelDifferential E x * (A⁻¹).val = ζ.kernelDifferential E x

namespace ProjectionIntertwining

variable {ρ : MatrixRepresentation G (Fin n)} {τ : MatrixRepresentation H (Fin n)}
  {σ : MatrixRepresentation G (Fin m)} {π : MatrixRepresentation H (Fin m)}
  {ξ ζ : MatrixRepresentation U (Fin n)} (h : ProjectionIntertwining E ρ τ σ π ξ ζ)

include h in
theorem kernel_map (x : Additive (lieKernel U K)) :
    h.A.val * (algebraMap K E).mapMatrix (ξ.kernelDifferential K x) * (h.A⁻¹).val =
      (algebraMap K E).mapMatrix (ζ.kernelDifferential K x) := by
  let f := IsScalarTower.toAlgHom F K E
  have a := h.kernel (Additive.ofMul (lieKernelMap U f x.toMul))
  change h.A.val * ξ.tangentMatrix E (lieKernelMap U f x.toMul) * (h.A⁻¹).val =
    ζ.tangentMatrix E (lieKernelMap U f x.toMul) at a
  rw [MatrixRepresentation.tangentMatrix_naturality,
    MatrixRepresentation.tangentMatrix_naturality] at a
  exact a

variable {B D B' D' : Type v} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D]
  [Group B'] [TopologicalSpace B'] [Group D'] [TopologicalSpace D']
  {S : Subgroup B} {T : Subgroup D} {S' : Subgroup B'} {T' : Subgroup D'}
  {M : B → Matrix (Fin n) (Fin n) K} {N : D → Matrix (Fin n) (Fin n) K}
  {P : B → Matrix (Fin m) (Fin m) K} {Q : D → Matrix (Fin m) (Fin m) K}
  {M' : B' → Matrix (Fin m) (Fin m) K} {N' : D' → Matrix (Fin m) (Fin m) K}
  [IsAffine G.X.left] [IsAffine H.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {f : Lie.AffinePoints G K ≃ₜ* S} {g : Lie.AffinePoints H K ≃ₜ* T}
  (c : RegularParameters G K r) (a : RegularParameters H K r)
  (hm : Realizes f M ρ) (hn : Realizes g N τ)

include h a hn in
omit [Algebra F K] [IsScalarTower F K E] in
theorem source_gram (hτ : (tangentTrace τ K).Nondegenerate) :
    (c.chartOf ρ f M hm.2.2).RegularGram := by
  have ht := c.relatedBy_chartOf a ρ τ f g M N h.equiv hm.2.2 hn.2.2 h.A h.source
  unfold Chart.RegularGram
  rw [← Chart.gramOf_tangent]
  apply ht.gram_det_ne_zero (c.comparison_det_unit a h.equiv)
  rw [Chart.gramOf_tangent]
  exact hn.gram_ne_zero a hτ

variable [IsAffine U.X.left] [CompleteSpace K] (u : RegularParameters U K k)
  (hp : Realizes f P σ) (hq : Realizes g Q π)
  {p : S →* S'} {q : T →* T'} {s : (Fin k → K) → S} {t : (Fin k → K) → T}
  (b : ProjectionChartPair (c.chartOf ρ f M hm.2.2) (c.chartOf σ f P hp.2.2) M' p s
    (u.matrixDerivative ξ) d)
  (z : ProjectionChartPair (a.chartOf τ g N hn.2.2) (a.chartOf π g Q hq.2.2) N' q t
    (u.matrixDerivative ζ) d)

include h in
theorem block (hi : Function.Injective (τ.kernelDifferential E)) :
    ∃ (L : Matrix (Fin k) (Fin d) E) (W : Matrix (Fin d) (Fin d) E),
      IsUnit W.det ∧ RelatedBy (kernelBlock L W) b.total.tangent z.total.tangent ∧
        RelatedBy W b.image.tangent z.image.tangent := by
  obtain ⟨hb, hb'⟩ := c.pair_frame hm hp b E
  obtain ⟨hz, hz'⟩ := a.pair_frame hn hq z E
  apply kernelBlock_of_frames hb hz hb' hz' h.equiv h.A h.C h.source h.pulled hi _
    z.pulled_zero b.transverse z.transverse
  intro i
  rw [b.kernel_tangent, z.kernel_tangent, u.matrixDerivative_apply, u.matrixDerivative_apply]
  exact h.kernel_map _

end ProjectionIntertwining
end Langlands.Stabilization.TwistedElliptic.TraceDensity
