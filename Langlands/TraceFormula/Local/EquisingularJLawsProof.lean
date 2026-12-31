import Langlands.TraceFormula.Local.EquisingularJConvergenceProof
import Langlands.TraceFormula.Local.EquisingularJRaoProof
import Langlands.TraceFormula.Local.TwistedCentralizerReductiveProof
import Langlands.TraceFormula.Local.RaoLogarithmProof
import Langlands.TraceFormula.Local.RaoLieStructureProof
import Langlands.TraceFormula.Local.RaoCocharacterProof
import Langlands.GroupScheme.Dynamic.ImproperParabolic

/-! # Convergence and analytic laws of the twisted equisingular integral -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
open scoped Endoscopy.Weighted.RationalLie

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- A triple determines the grading for Rao's density. At zero use the trivial grading. -/
private theorem adapted_cocharacter {F : Type u} [Field F] [CharZero F]
    {J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (X : RationalLie.Space J) (h : X = 0 ∨ ∃ H Y, IsSl2Triple H X Y) :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ J,
      (∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
        (X = 0 ∧ Lie.cocharacterLieVector χ = 0) := by
  rcases h with hx | ⟨H, Y, ht⟩
  · refine ⟨Dynamic.trivialCocharacter J, Or.inr ⟨hx, ?_⟩⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Dynamic.comp_trivialCocharacter J (Lie.gmInfinitesimal (1 : F)).val
  · obtain ⟨χ, hχ⟩ := raoCocharacter H X Y ht
    exact ⟨χ, Or.inl ⟨Y, hχ.symm ▸ ht⟩⟩

set_option maxHeartbeats 1500000 in
/-- The five analytic laws for continuous characters, obtained from finiteness of ordinary
twisted orbital mass over compact sets. -/
theorem equisingularJLaws : EquisingularJLawsStatement.{u,v,w} := by
  apply equisingularJConvergence.mpr
  intro F _ _ _ _ _ G _ _ _ hG θ hθ s A z hz hu p hp C dg _ m S hS
  subst p
  let J := identityComponent A.Z
  let j := identityComponentι A.Z ≫ A.i
  obtain ⟨hj, hJ⟩ := twistedCentralizerReductive hG hθ A
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : Smooth J.X.hom := hJ.smooth
  obtain ⟨z₀, hz₀⟩ := hz
  obtain ⟨X, hexp, hn⟩ := raoLogarithm j hj z₀ (hz₀.symm ▸ hu)
  obtain ⟨⟨β, hsymm, hnd, hinv, hg⟩, htr⟩ := raoLieStructure hJ
  obtain ⟨χ, hχ⟩ := adapted_cocharacter X (htr X hn)
  exact equisingularJRao hG hθ A hu C m hJ j hj rfl z₀ hz₀ χ X β
    hsymm hnd hinv (fun q _ => hg q) hχ hexp S hS

end Langlands.TraceFormula.Local
