import Langlands.Stabilization.StandardModel.FamilyTraces

/-! # Grouping the discrete character sum by its contributing simple data -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r

namespace FamilyTraces

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D) (U : Finset J.simple)

private theorem regroup {E : Type i} {S : Set E} (U : Finset S) {I : Type*}
    (p : I → ↥U) (f : E → ℂ) (g : I → ℂ)
    (h : ∀ e, (∑' l, if (p l).val.val = e then g l else 0) = f e) :
    (∑ e : ↥U, f e.val.val) = ∑' e, f e := by
  let emb : S ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hz : ∀ e ∉ U.map emb, f e = 0 := by
    intro e he
    have hn (l : I) : (p l).val.val ≠ e :=
      fun hle => he (Finset.mem_map.mpr ⟨(p l).val, (p l).property, hle⟩)
    rw [← h e]
    simp only [ite_eq_right (hn _), tsum_zero]
  rw [tsum_eq_sum hz, Finset.sum_map]
  exact Finset.sum_coe_sort U (fun e => f e.val)

private theorem weighted (g : J.simple) (Y : J.system.Fam) :
    B.iota g.val * trace J t c g Y = J.traced t c g.val Y := by
  rw [HeckeSystem.SimpleFamily.traced, dite_eq_left g.property]
  rfl

private theorem compare_piece (hU : Covers J t c U) (g : ↥U) (π : J.Models t c)
    (Y : J.system.Fam) :
    (J.expansion t c π).piece g.val.val Y =
    ∑' l, @ite ℂ (part J t c U hU l = g) (Classical.propDecidable _)
      ((J.expansion t c π).term l Y) 0 := by
  apply tsum_congr
  intro l
  have hi : (J.expansion t c π).coord l = g.val.val ↔ part J t c U hU l = g :=
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun b : ↥U => b.val.val) h⟩
  exact @if_congr _ _ _ _ (Classical.propDecidable _) _ _ _ _ hi rfl rfl

end FamilyTraces

open FamilyTraces

set_option maxHeartbeats 800000 in
theorem familyTraces : FamilyTracesStatement.{u,i,w,v,r} := by
  intro hFam hLev hProj hw hm ho hp F _ _ K _ _ _ A N Z E W _ _ L a B P C' J t c U hU hb hσ ht hd
  have hLift := (hFam hLev hProj B J.datum J.ell J.σ hb hσ).2.2.2.1
  obtain ⟨hn, hmodels⟩ := hw hm ho hp J t c ht
  refine ⟨fun e he => (hLift e he).1, hn, ?_⟩
  intro hs ha V _ M R _ ψ p e he X π
  let Q := families J t c U hs ha e he X
  let H := expansion J t c U hs ha e he X hU π
  obtain ⟨hpieces, hbound, hpos, _⟩ := hmodels π
  have htrace : ∀ g Y, Q.spectral.piece g Y = J.traced t c g.val.val Y :=
    fun g Y => weighted J t c g.val Y
  refine ⟨he, ?_, hbound hd, htrace, ?_, hpos⟩
  · intro g Y
    exact (htrace g Y).trans ((hpieces g.val.val Y).symm.trans (compare_piece J t c U hU g π Y))
  · intro Y
    exact (Finset.sum_congr rfl fun g _ => htrace g Y).trans
      (regroup U (part J t c U hU) (fun b => J.traced t c b Y)
        (fun l => (J.expansion t c π).term l Y) (fun b => hpieces b Y))

end Langlands.Stabilization.StandardModel
