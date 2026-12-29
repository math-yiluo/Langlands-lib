import Langlands.TraceFormula.Local.ConstantTerm.ArchDescent
import Langlands.TraceFormula.Local.ConstantTerm.SmoothHom
import Langlands.TraceFormula.Local.ConstantTerm.ArchFactorsProof
import Langlands.TraceFormula.Local.ConstantTerm.RealContinuityProof
import Langlands.TraceFormula.Local.ConstantTerm.OrbitalProof
import Langlands.TraceFormula.Local.ConstantTerm.ArchDetection

/-! # The normalized constant term on real and complex manifold tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean Langlands.GroupScheme
open Langlands.Stabilization.Local.WeightedReal Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints M)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints M)]
    {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β) (D : SourceData α) (R : SourceData β)
    (hc : ArchCompatible L D R) (P : LeviChart (rationalTwist α) (rationalTwist β))
    (hP : ArchRealizes L P)

include hc hP in
set_option maxHeartbeats 1000000 in
/-- For each realizing chart the continuous test map satisfies the normalized identity at all
common strongly regular pairs. -/
theorem ArchLevi.testMap :
    letI := rationalPoint_t2Space F G
    letI := rationalPoint_t2Space F M
    letI := rationalPoint_locallyCompactSpace F G
    letI := testTopology V (rationalPoints G)
    letI := testTopology W (rationalPoints M)
    let X := ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)
    let Y := ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)
    ∃ S : X →ₗ[ℂ] Y, Continuous S ∧
      (∀ f y, (S f).val y = P.constantTerm D.dg R.dg D.ω f.val y) ∧
      ∀ (p : Regular β) (q : Regular α), L.j p.val = q.val → ∀ f,
        (targetRoot p : ℂ) * sourceOrbital R p (S f) = (targetRoot q : ℂ) * sourceOrbital D q f := by
  intro X Y
  let := rationalPoint_t2Space F G
  let := rationalPoint_t2Space F M
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_locallyCompactSpace F M
  have hχ : Continuous D.ω := by
    refine Units.continuous_iff.mpr ⟨D.continuous, ?_⟩
    simpa only [Function.comp_def, map_inv] using D.continuous.comp continuous_inv
  have hG : SmoothTwist (rationalTwist α) 𝓘(ℝ,V) := fun x =>
    Flow.smooth_hom (G := rationalPoints G) (M := rationalPoints G)
      ⟨((rationalTwist α).ad x).toMonoidHom, ((rationalTwist α).continuousAd P.ambient x).continuous⟩
  have hM : SmoothTwist (rationalTwist β) 𝓘(ℝ,W) := fun y =>
    Flow.smooth_hom (G := rationalPoints M) (M := rationalPoints M)
      ⟨((rationalTwist β).ad y).toMonoidHom,
        ((rationalTwist β).continuousAd P.leviTopological y).continuous⟩
  obtain ⟨S, ⟨hS, hs, _⟩, _⟩ := realContinuity V W P hG hM (Flow.smooth_hom P.i)
    D.dg R.dg D.ω hχ 1 1
  have he (f : X) : (S f).val = P.constantTerm D.dg R.dg D.ω f.val := by
    have hh : f.val ∘ ((rationalTwist α).chartHomeomorph P.ambient 1).symm = f.val := by
      funext x
      rw [Function.comp_apply]
      apply congrArg f.val
      apply (Homeomorph.symm_apply_eq _).mpr
      exact (mul_one x).symm
    funext y
    rw [hS, hh]
    exact congrArg (P.constantTerm D.dg R.dg D.ω f.val) (mul_one y)
  refine ⟨S, hs, fun f => congrFun (he f), ?_⟩
  rintro p ⟨x,hx⟩ hp f
  have hj : P.j p.val = x := by rw [hP.2.1]; exact hp
  subst x
  let q : Regular α := ⟨P.j p.val, hx⟩
  obtain ⟨e, heq, hme⟩ := hc.2.2 p q hp
  obtain ⟨hmod, hfac⟩ := (archFactors G M α β D.reductive R.reductive D.finiteOrder
    R.finiteOrder L).2 P hP
  obtain ⟨hJ, hd⟩ := hfac p q hp
  have hdet : (targetRoot q : ℂ) = (targetRoot p : ℂ) * (NNReal.sqrt (P.modulus p.val) : ℂ) *
      (L.jac p.val : ℂ) := by
    rw [hd, hmod]
    simp only [Complex.ofReal_mul, Real.coe_sqrt]
  have hu : P.U ≤ D.ω.ker := by
    rw [hP.2.2.1]
    rintro _ ⟨u, rfl⟩
    exact hc.2.1 u
  have hchar : R.ω = D.ω.comp P.i.toMonoidHom := by
    ext m : 1
    exact (hc.1 m).trans (congrArg D.ω (hP.1 m).symm)
  change (targetRoot p : ℂ) * orbital (rationalTwist β) p.val le_rfl (R.orbit p) R.ω (S f).val = _
  rw [he, hchar]
  exact constantTermOrbital P D.dg R.dg p.val _ _ (R.orbit p) (D.orbit q) e
    (fun a => (heq a).trans (hP.1 a.val).symm) hme le_rfl le_rfl _ _ _ hJ hdet D.ω hχ hu
    f.val f.contMDiff.continuous f.hasCompactSupport (orbitalIntegrals.1 G V α D q f)

end Langlands.TraceFormula.Local.ConstantTerm
