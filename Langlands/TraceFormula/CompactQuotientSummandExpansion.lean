import Langlands.TraceFormula.CanonicalCompactL2Decomposition
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Representation.Unitary.DiscretePart

/-!
# The spectral expansion of the trace on a compact automorphic quotient

For a connected reductive group `G` over a number field `K` whose canonical automorphic quotient
`[G] = A_G G(K) \ G(𝔸_K)` is compact, `L²([G])` is a Hilbert sum of irreducible subrepresentations
`P i` of the right regular representation, and the trace of every trace-class operator on
`L²([G])`, in particular of an integrated operator `R(f)`, is the sum of the traces of its
compressions to the summands `P i`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- If the canonical automorphic quotient of `G` is compact, then `L²([G])` is the Hilbert sum of
a family of pairwise distinct irreducible subrepresentations `P i` of the right regular
representation, and for every trace-class operator `B` on `L²([G])` the compressions of `B` to
the `P i` are trace class and their traces sum to the trace of `B`. -/
theorem exists_compactQuotientSummandExpansion (hG : IsConnectedReductive G)
    (hX : CompactSpace (CanonicalQuotient K G)) :
    ∃ (I : Type) (P : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G)))
      (_ : ∀ i, CompleteSpace (P i)),
      Function.Injective P ∧
      (∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction K G centralSplitTorusCharacter hG) (P i)) ∧
      IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ) ∧
      ∀ B : Lp ℂ 2 (canonicalMeasure K G) →L[ℂ] Lp ℂ 2 (canonicalMeasure K G),
        IsTraceClass B →
        (∀ i, IsTraceClass (E := (P i : Submodule ℂ _))
          ((P i).orthogonalProjectionOnto ∘L B ∘L (P i).subtypeL)) ∧
        HasSum (fun i => operatorTrace (E := (P i : Submodule ℂ _))
            ((P i).orthogonalProjectionOnto ∘L B ∘L (P i).subtypeL))
          (operatorTrace B) := by
  obtain ⟨A, hA, hsum, -⟩ := canonicalCompactL2Decomposition hG hX
  have hc : ∀ i : A, CompleteSpace (i.val : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G))) :=
    fun i => (hA i.val i.property).2.1.completeSpace_coe
  refine ⟨A, fun i => i.val, hc, Subtype.val_injective, fun i => ?_, hsum, fun B hB => ?_⟩
  · obtain ⟨hne, hcl, hinv, hmin⟩ := hA i.val i.property
    exact ⟨hcl, hne, fun a x hx => hinv a x hx, fun W hW hWc hWinv =>
      hmin W hW hWc fun a x hx => hWinv a x hx⟩
  · obtain ⟨h1, -, h3, -⟩ := hilbertSumTrace.2 _ A (fun i => i.val) hsum B hB
    exact ⟨h1, h3⟩

end Langlands.TraceFormula
