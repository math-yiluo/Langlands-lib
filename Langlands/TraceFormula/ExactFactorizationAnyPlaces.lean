import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement
import Langlands.Representation.Character.CornerTrace

/-!
# The factorized trace of a summand for an arbitrary finite set of places

The exact factorization of the trace of `R(f)` on an irreducible summand `P` of `L²([G])`
(`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`) is stated for restricted tensor
products `f = f_∞ ⊗ ⊗_{p ∈ S} f_p ⊗ ⊗_{p ∉ S} 1_{U_p}` whose finite set of places `S` contains the
exceptional set `Ebad` of the summand. This module removes that restriction: for an arbitrary
finite set `S`, the trace is the same product, multiplied by the factors
`vol(U_p) · dim ρ_p^{U_p}` at the places `p ∈ Ebad \ S`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

/-- Enlarging the finite set of places of a restricted tensor product by places at which the
local factor is the indicator function of the integral subgroup does not change the function. -/
theorem indicator_prod_union_eq {Pl A : Type*} [DecidableEq Pl] {X : Pl → Type*}
    (S E : Finset Pl) (U : ∀ p, Set (X p)) (a : ∀ p, A → X p) (g : A → ℂ)
    (fs fs' : ∀ p, X p → ℂ) (hS : ∀ p ∈ S, fs' p = fs p)
    (hE : ∀ p ∈ E, p ∉ S → fs' p = (U p).indicator fun _ => (1 : ℂ)) (x : A) :
    {y : A | ∀ p ∉ S ∪ E, a p y ∈ U p}.indicator
        (fun y => g y * ∏ p ∈ S ∪ E, fs' p (a p y)) x =
      {y : A | ∀ p ∉ S, a p y ∈ U p}.indicator (fun y => g y * ∏ p ∈ S, fs p (a p y)) x := by
  have hunion : S ∪ E = S ∪ (E \ S) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint S (E \ S) := Finset.disjoint_sdiff
  have hprod : ∏ p ∈ S ∪ E, fs' p (a p x) =
      (∏ p ∈ S, fs p (a p x)) * ∏ p ∈ E \ S, (U p).indicator (fun _ => (1 : ℂ)) (a p x) := by
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => by rw [hS p hp]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [hE p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2]
  by_cases hx : ∀ p ∉ S, a p x ∈ U p
  · have hx' : ∀ p ∉ S ∪ E, a p x ∈ U p := fun p hp =>
      hx p fun h => hp (Finset.mem_union_left E h)
    rw [Set.indicator_of_mem (show x ∈ {y : A | ∀ p ∉ S, a p y ∈ U p} from hx),
      Set.indicator_of_mem (show x ∈ {y : A | ∀ p ∉ S ∪ E, a p y ∈ U p} from hx'), hprod]
    have hone : ∏ p ∈ E \ S, (U p).indicator (fun _ => (1 : ℂ)) (a p x) = 1 :=
      Finset.prod_eq_one fun p hp =>
        Set.indicator_of_mem (hx p (Finset.mem_sdiff.mp hp).2) _
    rw [hone, mul_one]
  · rw [Set.indicator_of_notMem (show x ∉ {y : A | ∀ p ∉ S, a p y ∈ U p} from hx)]
    obtain ⟨p, hpS, hpU⟩ : ∃ p, p ∉ S ∧ a p x ∉ U p := by
      by_contra h
      exact hx fun p hp => by_contra fun hu => h ⟨p, hp, hu⟩
    by_cases hpE : p ∈ E
    · by_cases hx' : x ∈ {y : A | ∀ p ∉ S ∪ E, a p y ∈ U p}
      · rw [Set.indicator_of_mem hx', hprod]
        have hzero : ∏ p ∈ E \ S, (U p).indicator (fun _ => (1 : ℂ)) (a p x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hpE, hpS⟩)
            (Set.indicator_of_notMem hpU _)
        rw [hzero, mul_zero, mul_zero]
      · exact Set.indicator_of_notMem hx' _
    · have hx' : x ∉ {y : A | ∀ p ∉ S ∪ E, a p y ∈ U p} :=
        fun (h : ∀ q ∉ S ∪ E, a q x ∈ U q) => hpU (h p (by
          simp only [Finset.mem_union, not_or]
          exact ⟨hpS, hpE⟩))
      exact Set.indicator_of_notMem hx' _

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
  (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
  {V : Langlands.Global.FinitePlace F → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  (ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p))
  (hρ : ∀ p, IsAdmissible (ρ p))
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
  (hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖)
  (hσmeas : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μinf)

omit [μinf.IsHaarMeasure] in
include hU in
open Classical in
/-- **The factorized trace for an arbitrary finite set of places.** Suppose that the trace of
the compression of `R(f)` to `P` factorizes, with constant `c`, for the restricted tensor
products `f` whose set of places contains `Ebad`. Then for the restricted tensor product `f`
attached to an arbitrary finite set `S`, the trace is `c · tr σ(f_∞) · ∏_{p ∈ S} Θ_p(f_p)` times
the product over `p ∈ Ebad \ S` of `vol(U_p) · dim ρ_p^{U_p}`. -/
theorem operatorTrace_compression_of_factorization
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (c : ℝ)
    (hform : ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
        let σf : H →L[ℂ] H :=
          Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf
        IsTraceClass σf →
        ∀ fs : ∀ p : Langlands.Global.FinitePlace F,
            SchwartzBruhat (PlaceGroupPoints F G (.inr p)),
          let f : AdelicGroupPoints F G → ℂ := fun x =>
            {y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}.indicator
              (fun y => finf (infinite F G y) * ∏ p ∈ S, fs p (atPlace F G (.inr p) y)) x
          ∀ hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)),
            let RPf : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
              canonicalIntegratedAction F G hG f hf ∘L P.subtypeL
            IsTraceClass (E := (P : Submodule ℂ _)) RPf →
              operatorTrace (E := (P : Submodule ℂ _)) RPf =
                (c : ℂ) * operatorTrace σf *
                  ∏ p ∈ S, Character.distribution (μp p) (ρ p) (hρ p) (fs p))
    (S : Finset (Langlands.Global.FinitePlace F))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf))
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (f : AdelicGroupPoints F G → ℂ)
    (hfdef : ∀ x, f x =
      {y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}.indicator
        (fun y => finf (infinite F G y) * ∏ p ∈ S, fs p (atPlace F G (.inr p) y)) x)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hRP : IsTraceClass (E := (P : Submodule ℂ _))
      (P.orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L P.subtypeL)) :
    operatorTrace (E := (P : Submodule ℂ _))
        (P.orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L P.subtypeL) =
      (c : ℂ) *
        operatorTrace
          (Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf) *
        (∏ p ∈ S, Character.distribution (μp p) (ρ p) (hρ p) (fs p)) *
        ∏ p ∈ Ebad \ S, ((μp p).real (U p : Set (PlaceGroupPoints F G (.inr p))) : ℂ) *
          (Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) : ℂ) := by
  let fs' : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G (.inr p)) := fun p =>
    if p ∈ S then fs p else Hecke.TestFunction.subgroupIndicator (U p) (hU p)
  have hfs'S : ∀ p ∈ S, fs' p = fs p := fun p hp => by simp [fs', hp]
  have hfs'E : ∀ p, p ∉ S → fs' p = Hecke.TestFunction.subgroupIndicator (U p) (hU p) :=
    fun p hp => by simp [fs', hp]
  have hfeq : f = fun x =>
      {y : AdelicGroupPoints F G | ∀ p ∉ S ∪ Ebad, atPlace F G (.inr p) y ∈ U p}.indicator
        (fun y => finf (infinite F G y) *
          ∏ p ∈ S ∪ Ebad, fs' p (atPlace F G (.inr p) y)) x := by
    funext x
    rw [hfdef x]
    exact (indicator_prod_union_eq S Ebad (fun p => (U p : Set (PlaceGroupPoints F G (.inr p))))
      (fun p y => atPlace F G (.inr p) y) (fun y => finf (infinite F G y))
      (fun p => (fs p : PlaceGroupPoints F G (.inr p) → ℂ))
      (fun p => (fs' p : PlaceGroupPoints F G (.inr p) → ℂ))
      (fun p hp => by rw [hfs'S p hp])
      (fun p _ hp => by
        rw [hfs'E p hp]
        rfl) x).symm
  subst hfeq
  rw [hform (S ∪ Ebad) Finset.subset_union_right finf hfinf hσf fs' hf hRP]
  have hunion : S ∪ Ebad = S ∪ (Ebad \ S) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, Finset.prod_union Finset.disjoint_sdiff, ← mul_assoc]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hfs'S p hp]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfs'E p (Finset.mem_sdiff.mp hp).2]
    exact Character.distribution_subgroupIndicator (μp p) (ρ p) (hρ p) (U p) (hU p)

end Langlands.TraceFormula
