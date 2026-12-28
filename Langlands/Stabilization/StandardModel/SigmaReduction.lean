import Langlands.Stabilization.StandardModel.PinningChart
import Langlands.Stabilization.StandardModel.TorusComparisonProof

/-! # From the matrix and folding theorems to the two expansions -/
noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair WeylCoordinates RegularSlice
open Langlands.LinearAlgebra

theorem RegularComparison.comparison (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hc : MatrixSubtorusCentralizerStatement) (hW : MatrixWeylStatement)
    (hfold : FoldingEllipticStatement.{0,0,0}) : RegularComparison.Comparison := by
  intro n G hr _ g hg _ _ hex
  obtain ⟨s,hsg,hf⟩ := hex
  have hs := mem_group hg hsg
  obtain ⟨P⟩ := MaximalTorus.exists_based (cent G s)
  obtain ⟨A,ha,_,han⟩ := ambient hr hs hf P
  have haz := full_centralizer hm hc hr hs hf P A ha
  obtain ⟨Q,hQ,hl,ho⟩ := exists_ordered P A ha hr haz
  have hz := haz.trans hQ.symm
  have hn : s ∈ Subgroup.normalizer (Q.T : Set _) := by rw [hQ]; exact han
  obtain ⟨U⟩ := ChartWeyl.exists_data hm hw hW hr Q
  obtain ⟨t,ht,huf,hp⟩ := Pinning.translate Q U P hl hm hw hr hs hf hz hn ho
  have hug : s*t ∈ Component G g := SigmaUnionReduction.same.mp
    ((SigmaUnionReduction.right_mul hs (Q.le ht)).trans (SigmaUnionReduction.same.mpr hsg))
  have hu := mem_group hg hug
  have hnu : s*t ∈ Subgroup.normalizer (Q.T : Set _) :=
    Subgroup.mul_mem _ hn (Subgroup.le_normalizer ht)
  obtain ⟨F⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp hnu)
  let B := Pinning.shift P Q hl hz ht
  obtain ⟨V⟩ := ChartWeyl.exists_data hm hw hW (SliceNormalizer.red hr hu huf) B
  have hpin := Pinning.pinned P Q hl hz ht U ho hp
  have hL := lifts B Q hl F U hr hu huf hnu hz ho V hpin
  obtain ⟨D,hD,hord⟩ := Pinning.ordered_fibre B Q hl hr hu huf ho
  exact ⟨_,hug,huf,B,D,hD,RegularSlice.compare hm hw hW hfold hr hu huf hug B D hD Q hl
    hord hnu F U hL⟩

theorem sigmaReduction (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hc : MatrixSubtorusCentralizerStatement) (hW : MatrixWeylStatement)
    (hfold : FoldingEllipticStatement.{0,0,0}) : SigmaStatement :=
  RegularComparison.reduce torusComparison (RegularComparison.comparison hm hw hc hW hfold)

end Langlands.Stabilization.StandardModel
