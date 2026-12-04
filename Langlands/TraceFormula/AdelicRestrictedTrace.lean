import Langlands.TraceFormula.RestrictedProductCornerTrace
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.Global.AdelicGroupProduct

/-! # Enlarging the finite set of displayed places in an adelic trace -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.Hecke

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "G𝔸" => AdelicGroupPoints F G

/-- The restricted product of the displayed factors and the omitted subgroup indicators. -/
abbrev restrictedAdelicTest (U : ∀ p : Place, OpenSubgroup (Gₚ p))
    (S : Finset Place) (finf : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) : G𝔸 → ℂ :=
  {x : G𝔸 | ∀ p ∉ S, atPlace F G (Sum.inr p) x ∈ U p}.indicator
    (fun x => finf (infinite F G x) * ∏ p ∈ S, fs p (atPlace F G (Sum.inr p) x))

open scoped Classical in
/-- Adjoining subgroup indicators leaves the adelic test function unchanged. -/
theorem restrictedAdelicTest_enlarge (U : ∀ p : Place, OpenSubgroup (Gₚ p))
    (hU : ∀ p, IsCompact (U p : Set (Gₚ p))) {S T : Finset Place} (hST : S ⊆ T)
    (finf : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) :
    restrictedAdelicTest U T finf
      (fun p => if p ∈ S then fs p else TestFunction.subgroupIndicator (U p) (hU p)) =
      restrictedAdelicTest U S finf fs := by
  classical
  funext x
  simpa only [restrictedAdelicTest, Set.indicator_apply, Set.mem_ofPred_eq] using
    restrictedProduct_enlarge hST (fun p => atPlace F G (Sum.inr p) x ∈ U p)
      (finf (infinite F G x)) (fun p => fs p (atPlace F G (Sum.inr p) x))
      (fun p =>
        (if p ∈ S then fs p else TestFunction.subgroupIndicator (U p) (hU p))
          (atPlace F G (Sum.inr p) x))
      (fun p hp => by rw [ite_eq_left hp])
      (fun p _ hp => by
        rw [ite_eq_right hp, TestFunction.subgroupIndicator_apply, Set.indicator_apply]
        rfl)

section Trace

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  (U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p)))
  [∀ p, (μp p).IsHaarMeasure]
  {V : Langlands.Global.FinitePlace F → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  (ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p))
  (hρ : ∀ p, IsAdmissible (ρ p))
  (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]

local notation "θ" => fun p => Character.distribution (μp p) (ρ p) (hρ p)
local notation "d" => fun p => Module.finrank ℂ (fixedVectors (ρ p) (OpenSubgroup.toSubgroup (U p)))
local notation "Rf" => fun f hf =>
  P.orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L P.subtypeL

open scoped Classical in
/-- Rewriting the trace of a test with arbitrary displayed factors at `Ω` and corner factors
at `T`, given a trace factorization valid on finite sets containing the summand's exceptional
set `B`. The omitted indicators outside `Ω` have mass one. -/
theorem trace_restrictedAdelicTest_corner (Ω T B : Finset Place) (hdisj : Disjoint Ω T)
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ p ∉ Ω, d p ≤ 1) (hB : ∀ p ∉ B, d p = 1)
    (finf : G∞ → ℂ) (base : ℂ)
    (htrace : ∀ S : Finset Place, B ⊆ S →
      ∀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p),
        ∀ hf : Integrable (restrictedAdelicTest U S finf fs)
            (Measure.haar : Measure G𝔸),
          IsTraceClass (Rf _ hf) →
          operatorTrace (Rf _ hf) = base * ∏ p ∈ S, θ p (fs p))
    (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (a : ∀ p, HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (χ : Place → ℂ)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hχ : ∀ p ∈ T, d p = 1 →
      ∀ x, cornerAction (μp p) (ρ p) (hρ p).1 (U p) (hU p) (a p) x = χ p • x)
    (hf : Integrable (restrictedAdelicTest U (Ω ∪ T) finf fs)
      (Measure.haar : Measure G𝔸))
    (hRf : IsTraceClass (Rf _ hf)) :
    operatorTrace (Rf _ hf) =
      if ∀ p ∉ Ω, d p = 1 then (base * ∏ p ∈ Ω, θ p (fs p)) * ∏ p ∈ T, χ p else 0 := by
  classical
  let fs' : ∀ p : Place, SchwartzBruhat (Gₚ p) := fun p =>
    if p ∈ Ω ∪ T then fs p else TestFunction.subgroupIndicator (U p) (hU p)
  have hf' : restrictedAdelicTest U ((Ω ∪ T) ∪ B) finf fs' =
      restrictedAdelicTest U (Ω ∪ T) finf fs :=
    restrictedAdelicTest_enlarge U hU Finset.subset_union_left finf fs
  have hi : Integrable (restrictedAdelicTest U ((Ω ∪ T) ∪ B) finf fs') Measure.haar :=
    hf' ▸ hf
  have hOp : Rf _ hi = Rf _ hf := by
    simp only [hf']
  rw [← hOp, htrace _ Finset.subset_union_right fs' hi (hOp ▸ hRf)]
  refine restrictedTrace_cornerProduct Ω T B hdisj d base (fun p => θ p (fs p)) χ
    (fun p => θ p (fs' p)) hd hB ?_ ?_ ?_
  · intro p hp
    rw [show fs' p = fs p by simp only [fs', ite_eq_left (Finset.mem_union_left T hp)]]
  · intro p hp
    rw [show fs' p = fs p by simp only [fs', ite_eq_left (Finset.mem_union_right Ω hp)], ha p hp]
    by_cases h : d p = 1
    · rw [ite_eq_left h]
      exact Character.distribution_cornerTest_eq_scalar _ _ _ _ _ h _ _ (hχ p hp h)
    · rw [ite_eq_right h]
      have hb := hd p (fun hpΩ => Finset.disjoint_left.mp hdisj hpΩ hp)
      have hzero : d p = 0 := by omega
      exact Character.distribution_cornerTest_eq_zero _ _ _ _ _ hzero _
  · intro p _ hp
    rw [show fs' p = TestFunction.subgroupIndicator (U p) (hU p) by
      simp only [fs', ite_eq_right hp],
      ← Character.cornerTest_one_of_measure_eq_one (μp p) (U p) (hU p)
        (hμ p fun hpΩ => hp (Finset.mem_union_left T hpΩ))]
    exact Character.distribution_cornerTest_one _ _ _ _ _

end Trace

section SpectralSum

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  (U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p)))
  [∀ p, (μp p).IsHaarMeasure]
  {Idx : Type*} {V : Idx → Langlands.Global.FinitePlace F → Type}
  [∀ i p, AddCommGroup (V i p)] [∀ i p, Module ℂ (V i p)]
  (ρ : ∀ i p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V i p))
  (hρ : ∀ i p, IsAdmissible (ρ i p))
  (P : Idx → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
  [∀ i, CompleteSpace (P i)]

local notation "θ" => fun i p => Character.distribution (μp p) (ρ i p) (hρ i p)
local notation "d" => fun i p =>
  Module.finrank ℂ (fixedVectors (ρ i p) (OpenSubgroup.toSubgroup (U p)))
local notation "Rf" => fun i f hf =>
  Submodule.orthogonalProjectionOnto (P i) ∘L canonicalIntegratedAction F G hG f hf ∘L
    Submodule.subtypeL (P i)

open scoped Classical in
/-- A sum of compressed traces for a restricted adelic test reduces to the
summands with fixed lines at every place outside `Ω`. Corner tests at the
places in `T` contribute the product of their scalars on those lines. -/
theorem hasSum_trace_restrictedAdelicTest_corner (Ω : Finset Place)
    (T : Finset {p : Place // p ∉ Ω}) (B : Idx → Finset Place)
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ i p, p ∉ Ω → d i p ≤ 1)
    (hB : ∀ i p, p ∉ B i → d i p = 1)
    (finf : G∞ → ℂ) (base : Idx → ℂ)
    (htrace : ∀ i (S : Finset Place), B i ⊆ S →
      ∀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p),
        ∀ hf : Integrable (restrictedAdelicTest U S finf fs) (Measure.haar : Measure G𝔸),
          IsTraceClass (Rf i _ hf) →
          operatorTrace (Rf i _ hf) = base i * ∏ p ∈ S, θ i p (fs p))
    (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (a : ∀ p, HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (χ : Idx → Place → ℂ)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hχ : ∀ i (p : {p : Place // p ∉ Ω}), p ∈ T → d i p = 1 →
      ∀ x, cornerAction (μp p) (ρ i p) (hρ i p).1 (U p) (hU p) (a p) x = χ i p • x)
    (hf : Integrable (restrictedAdelicTest U
      (Ω ∪ T.map (Function.Embedding.subtype (· ∉ Ω))) finf fs) (Measure.haar : Measure G𝔸))
    (hRf : ∀ i, IsTraceClass (Rf i _ hf))
    {s : ℂ} (hsum : HasSum (fun i => operatorTrace (Rf i _ hf)) s) :
    HasSum (fun i : {i : Idx // ∀ p ∉ Ω, d i p = 1} =>
      (base i * ∏ p ∈ Ω, θ i p (fs p)) * ∏ p ∈ T, χ i p) s := by
  classical
  let T' := T.map (Function.Embedding.subtype (· ∉ Ω))
  have hdisj : Disjoint Ω T' := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp'
    exact q.2 hp
  have hterm (i : Idx) :
      operatorTrace (Rf i _ hf) =
        if ∀ p ∉ Ω, d i p = 1 then
          (base i * ∏ p ∈ Ω, θ i p (fs p)) * ∏ p ∈ T, χ i p
        else 0 := by
    have h := trace_restrictedAdelicTest_corner hG U hU μp (ρ i) (hρ i) (P i)
      Ω T' (B i) hdisj hμ (hd i) (hB i) finf (base i) (htrace i) fs a (χ i)
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        exact ha q hq)
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        exact hχ i q hq) hf (hRf i)
    simpa only [T', Finset.prod_map, Function.Embedding.subtype_apply] using h
  let I : Set Idx := {i | ∀ p ∉ Ω, d i p = 1}
  have hsupp : Function.support (fun i => operatorTrace (Rf i _ hf)) ⊆ I := by
    intro i hi
    by_contra hn
    exact hi ((hterm i).trans (ite_eq_right (show ¬ ∀ p ∉ Ω, d i p = 1 from hn)))
  refine ((hasSum_subtype_iff_of_support_subset hsupp).2 hsum).congr_fun ?_
  intro i
  exact ((hterm i).trans (ite_eq_left i.2)).symm

end SpectralSum

end Langlands.TraceFormula
