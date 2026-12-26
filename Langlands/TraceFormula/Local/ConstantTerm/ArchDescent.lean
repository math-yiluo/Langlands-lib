import Langlands.TraceFormula.Local.ConstantTerm.Archimedean
import Langlands.Stabilization.Local.WeightedReal.CutoffExtension

/-! # The constant term on real and complex orbital quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean Langlands.GroupScheme
open Langlands.Stabilization.Local.WeightedReal
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

universe u

/-- Restriction of characters, triviality on the radical and a common Haar measure on the
full centralizer at common strongly regular points. -/
def ArchCompatible {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : ArchLevi α β) (D : SourceData α) (R : SourceData β) : Prop :=
  (∀ m, R.ω m = D.ω (L.i m)) ∧
  (∀ u, D.ω (rationalPoints.map (L.radical ≫ L.incl) u) = 1) ∧
  ∀ (p : Regular β) (q : Regular α), L.j p.val = q.val →
    ∃ e : (rationalTwist β).centralizer p.val ≃ₜ* (rationalTwist α).centralizer q.val,
      (∀ a, (e a).val = L.i a.val) ∧ MeasurePreserving e (R.orbit p).dh (D.orbit q).dh

/-- Descent on the full orbital quotients. The same linear map represents every compatible
choice of compact subgroup and parabolic with the given inclusions. Each test map is continuous
in the manifold test topologies, and satisfies the discriminant-normalized orbital identity. -/
def ArchDescentStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints M)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints M)]
    (α : G ≅ G) (β : M ≅ M) (L : ArchLevi α β) (D : SourceData α) (R : SourceData β),
    ArchCompatible L D R →
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space F G
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space F M
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_locallyCompactSpace F G
    letI := testTopology V (rationalPoints G)
    letI := testTopology W (rationalPoints M)
    let X := ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)
    let Y := ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)
    ∃ (A : Submodule ℂ X) (B : Submodule ℂ Y),
      (∀ f : X, f ∈ A ↔ ∀ q : Regular α, sourceOrbital D q f = 0) ∧
      (∀ g : Y, g ∈ B ↔ ∀ p : Regular β, sourceOrbital R p g = 0) ∧
      ∃! T : (X ⧸ A) →ₗ[ℂ] (Y ⧸ B),
        ∀ L' : ArchLevi α β, L'.i = L.i → L'.j = L.j → ArchCompatible L' D R →
          (∃ P, ArchRealizes L' P) ∧
          ∀ P, ArchRealizes L' P →
          ∃ S : X →ₗ[ℂ] Y, Continuous S ∧
            (∀ f y, (S f).val y = P.constantTerm D.dg R.dg D.ω f.val y) ∧
            (∀ f, T (A.mkQ f) = B.mkQ (S f)) ∧
            ∀ (p : Regular β) (q : Regular α), L'.j p.val = q.val → ∀ f,
              (targetRoot p : ℂ) * sourceOrbital R p (S f) =
                (targetRoot q : ℂ) * sourceOrbital D q f

end Langlands.TraceFormula.Local.ConstantTerm
