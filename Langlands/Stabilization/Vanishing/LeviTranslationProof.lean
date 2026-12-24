import Langlands.Stabilization.Vanishing.LeviTranslation
import Langlands.Stabilization.Vanishing.CanonicalProductProof
import Langlands.Stabilization.Vanishing.LeviRestrictionProof
import Langlands.Stabilization.Vanishing.FactorProductProof

/-! # Translation on all strongly regular rows -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {L : LeviRows S V} {A B : Ambient S ζ} {C : ZCover S} {N : LeviTerms L}
  {X : Restriction L A} {Y : Restriction L B}
  {U : V → Type} [∀ i, CommGroup (U i)] {χ : ∀ i, U i →* ℂˣ} {z : ∀ i, U i}

theorem ShiftPair.factor {q : L.Row} {p : LeviRows.Points S V} {h : L.Matches q p}
    (e : ShiftPair C N X Y χ z q p h) (hV : S.IsAdmissible V) :
    Y.factor q p = ((∏ i, χ i (z i))⁻¹ : ℂˣ).val * X.factor q p := by
  obtain ⟨E, hE, _⟩ := e.first.exists_complete V ∅
  obtain ⟨O, hO, ho⟩ := e.second.exists_complete V E
  have hfirst : e.first.Complete V O := by
    refine ⟨hO.1, fun v hv => hE.2 v ?_⟩
    intro hm
    apply hv
    rcases Finset.mem_union.mp hm with hi | hi
    · exact Finset.mem_union_left _ hi
    exact ho hi
  let x := X.pairs q p h
  let y := Y.pairs q p h
  let P := e.first.product O x
  let Q := e.second.product O y
  have hp := (canonicalProduct e.first V hV x).2 O hfirst
  have hq := (canonicalProduct e.second V hV y).2 O hO
  have hn : e.second.numerator y (Y.correction q) = e.first.numerator x (X.correction q) := by
    funext i k
    exact (e.second_levi i k).trans (e.first_levi i k).symm
  have eq := (factorProduct (fun i : V => Field.absoluteGaloisGroup (AtPlace F i.val))
    U z χ P Q hp.1 hq.1 e.between e.atPlace
    (fun o => e.outside o.val (Finset.disjoint_right.mp hO.1 o.property))
    (e.adelic O hfirst hO)).2.2 (e.first.numerator x (X.correction q))
  rw [X.factor_eq q p h, Y.factor_eq q p h, hp.2, hq.2, hn]
  exact congrArg Units.val eq

theorem Shift.transforms (hs : Shift C N X Y χ z) (J : SourceTests S ζ V) :
    Transforms J X Y (∏ i, χ i (z i))⁻¹ := by
  suffices hf : ∀ q p, Y.factor q p = ((∏ i, χ i (z i))⁻¹ : ℂˣ).val * X.factor q p from
    ⟨hf, X.transfer_eq J Y _ hf⟩
  intro q p
  by_cases h : L.Matches q p
  · obtain ⟨e⟩ := hs q p h
    exact e.factor J.admissible
  have hx := not_ne_iff.mp (mt (X.support q p).mp h)
  have hy := not_ne_iff.mp (mt (Y.support q p).mp h)
  rw [hx, hy, mul_zero]

theorem leviTranslation (J : SourceTests S ζ V) (L : LeviRows S V) (C : ZCover S)
    (N : LeviTerms L) {A B : Ambient S ζ} (X : Restriction L A) (Y : Restriction L B)
    {U : V → Type} [∀ i, CommGroup (U i)] (χ : ∀ i, U i →* ℂˣ) (z : ∀ i, U i) :
    LeviTranslationStatement J L C N X Y χ z := by
  refine ⟨fun hs => hs.transforms J, fun hs => ?_⟩
  simpa only [Pi.inv_apply, map_inv, Finset.prod_inv_distrib, inv_inv] using hs.transforms J

end Langlands.Stabilization.Vanishing
