import Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficients

/-! # Recovery of the class coefficients from the trace formula difference -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme

universe u t

namespace GeometricSide

variable {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} (B : GeometricSide.{u} D K V)

theorem term_eq (O : B.Class) (g : D.Test) :
    B.term O g = ∑ k, (B.rows.a O k - B.rows.b O k) * B.value O k g := by
  rw [term, B.rows.invariant, B.rows.endoscopic]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, value]

theorem term_zero (O : B.Class) (g : D.Test)
    (h : O ∈ B.exceptional → ∀ k, B.value O k g = 0) : B.term O g = 0 := by
  by_cases ho : O ∈ B.exceptional
  · rw [B.term_eq]
    exact Finset.sum_eq_zero fun k _ => by rw [h ho k, mul_zero]
  · rw [term, B.reduced O ho, sub_self]

theorem recover (hi : B.Independent) (hz : ∀ g : D.Test, IsUnitOff K.L V g.val → B.difference g = 0)
    (O : B.Class) (ho : O ∈ B.exceptional) : B.rows.a O = B.rows.b O := by
  have h (g : ↥(B.isolates O)) : B.term O g.val = 0 := by
    have eq : B.difference g.val = B.term O g.val := by
      apply finsum_eq_single
      intro R hR
      exact B.term_zero R g.val (fun hr => g.property.2 R hr hR)
    exact eq.symm.trans (hz g.val g.property.1)
  funext k
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (hi O ho) (fun i => B.rows.a O i - B.rows.b O i) ?_ k
  funext g
  simpa only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (B.term_eq O g.val).symm.trans (h g)

end GeometricSide

theorem orbitalCoefficients : OrbitalCoefficientsStatement.{u,t} := by
  intro F _ _ G _ _ D K V B
  refine ⟨B.term_eq, ?_, ?_⟩
  · intro A p hp f hf g hg
    exact finsum_eq_zero_of_forall_eq_zero fun O =>
      B.term_zero O g (hf hp f rfl g hg O)
  · intro hi hz
    have he := B.recover hi hz
    refine ⟨he, fun O => ?_⟩
    by_cases ho : O ∈ B.exceptional
    · rw [B.rows.endoscopic, B.rows.invariant, he O ho]
    · exact B.reduced O ho

end Langlands.Stabilization.Spectral.Theorem
