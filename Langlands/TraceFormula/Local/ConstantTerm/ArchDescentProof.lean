import Langlands.TraceFormula.Local.ConstantTerm.ArchTestMap
import Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Descent of the archimedean constant term to full orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean Langlands.GroupScheme
open Langlands.Stabilization.Local.WeightedReal Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

private def rawForm {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {α : G ≅ G} (D : SourceData α) (q : Regular α) :
    ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ :=
  integrateForms (D.orbit q).ν
    (GeometricTransfer.ArchIntegrals.restriction (rationalTwist α) q.val D.ω
      (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G))) (orbitalIntegrals.1 G V α D q)

set_option maxHeartbeats 1600000 in
/-- The normalized constant term induces a unique linear map on the full orbital quotients,
simultaneously for all compatible coordinates with the given inclusions. -/
theorem archDescent : ArchDescentStatement.{u} := by
  intro F _ G M _ _ _ _ _ _ V _ _ _ _ _ W _ _ _ _ _ α β L D R hc X Y
  let := rationalPoint_t2Space F G
  let := rationalPoint_t2Space F M
  let := rationalPoint_locallyCompactSpace F G
  let := testTopology V (rationalPoints G)
  let := testTopology W (rationalPoints M)
  let A : Submodule ℂ X := ⨅ q : Regular α, LinearMap.ker (rawForm V D q)
  let B : Submodule ℂ Y := ⨅ p : Regular β, LinearMap.ker (rawForm W R p)
  have ha (f : X) : f ∈ A ↔ ∀ q : Regular α, sourceOrbital D q f = 0 := by
    simp only [A, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hb (g : Y) : g ∈ B ↔ ∀ p : Regular β, sourceOrbital R p g = 0 := by
    simp only [B, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  refine ⟨A, B, ha, hb, ?_⟩
  have detect (g : Y) (hz : ∀ (p : Regular β) (q : Regular α), L.j p.val = q.val →
      (targetRoot p : ℂ) * sourceOrbital R p g = 0) : g ∈ B := by
    apply (hb g).2
    refine L.detect D R g.val g.contMDiff.continuous g.hasCompactSupport ?_
    intro p q he
    have hn := p.property.some.semisimple.movingDet_ne_zero R.reductive R.finiteOrder
    have hp : 0 < targetRoot p := Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hn) _)
    exact (mul_eq_zero.mp (hz p q he)).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')
  have hr (L' : ArchLevi α β) : ∃ P, ArchRealizes L' P :=
    (archFactors G M α β D.reductive R.reductive D.finiteOrder R.finiteOrder L').1
  obtain ⟨P, hP⟩ := hr L
  obtain ⟨S, _, hs, ho⟩ := L.testMap V W D R hc P hP
  have hk : A ≤ LinearMap.ker (B.mkQ.comp S) := by
    intro f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    apply detect
    intro p q he
    rw [ho p q he, (ha f).1 hf q, mul_zero]
  refine ⟨A.liftQ (B.mkQ.comp S) hk, ?_, ?_⟩
  · intro L' _ hj hc'
    refine ⟨hr L', ?_⟩
    intro P' hP'
    obtain ⟨S', hct, hs', ho'⟩ := L'.testMap V W D R hc' P' hP'
    refine ⟨S', hct, hs', ?_, ho'⟩
    intro f
    change B.mkQ (S f) = B.mkQ (S' f)
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    apply detect
    intro p q he
    have he' : L'.j p.val = q.val := by rw [hj]; exact he
    change (targetRoot p : ℂ) * rawForm W R p (S f - S' f) = 0
    rw [map_sub, mul_sub, sub_eq_zero]
    exact (ho p q he f).trans (ho' p q he' f).symm
  · intro T hT
    obtain ⟨S', _, hs', ht, _⟩ := (hT L rfl rfl hc).2 P hP
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := A.mkQ_surjective x
    rw [ht]
    change B.mkQ (S' f) = B.mkQ (S f)
    exact congrArg B.mkQ (Subtype.ext (funext fun y => (hs' f y).trans (hs f y).symm))

end Langlands.TraceFormula.Local.ConstantTerm
