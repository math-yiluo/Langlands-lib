import Langlands.TraceFormula.FamilyTraceAtHeckeTests
import Langlands.TraceFormula.SummandArchimedeanComponent
import Langlands.TraceFormula.HeckeArchimedeanFibreSeparation
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Hecke.UnimodularStar

/-!
# Comparison of two families of automorphic summands at Hecke tests

Let `G₁` and `G₂` be reductive groups over a number field `F` whose archimedean points are
identified with `GL_n(F ⊗ ℝ)` and whose local points at the finite places off a finite set `T₀`
are identified with each other, compatibly with Haar measures and with compact open subgroups.
Suppose that families of irreducible summands of `L²([G₁])` and of `L²([G₂])` are given whose
traces at corresponding restricted tensor product test functions, with Hecke elements off
`T₀`, have proportional sums. Then for every summand of the first family, the coefficients of
the summands of both families with its Hecke characters off `T₀` and its archimedean component
have the same sum. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.Hecke.HeckeAlgebra.Corner

universe uG uH

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  (e : G ≃ₜ* H) (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H))

/-- The pullback of Hecke algebras commutes with the involutions. -/
theorem pullback_star (he : MeasurePreserving e μG μH) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    (f : Corner μH L hL) :
    pullback e μG μH K hK L hL he hKL (star f) = star (pullback e μG μH K hK L hL he hKL f) := by
  apply Subtype.ext
  apply TestFunction.ext
  intro x
  change (starRingEnd ℂ) (f (e x)⁻¹) = (starRingEnd ℂ) (f (e x⁻¹))
  rw [map_inv]

end Langlands.Hecke.HeckeAlgebra.Corner

namespace Langlands.TraceFormula

section OneGroup

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {n : ℕ} (einf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL F n)
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]

open Classical in
/-- The restricted tensor product test function on `G(𝔸_F)` with archimedean factor
`finf ∘ einf`, factors `fs₀ p` at the places `p ∈ T₀`, the functions of the Hecke elements
`h x` at the places `x` of a finite set `T` of places off `T₀`, and the indicator functions of
the subgroups `U p` at all other finite places. -/
def heckeAdelicTest (T₀ : Finset (Langlands.Global.FinitePlace F))
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (finf : SmoothCompactKernel F n)
    (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ T₀})
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x)) :
    AdelicGroupPoints F G → ℂ := fun x =>
  {y : AdelicGroupPoints F G | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
      atPlace F G (.inr p) y ∈ U p}.indicator
    (fun y => finf.val.val (einf (infinite F G y)) *
      ∏ p ∈ T₀ ∪ T.map (Function.Embedding.subtype _),
        heckeTestFamily U hU μp T₀ fs₀ h p (atPlace F G (.inr p) y)) x

variable {U hU μp}
variable {μinf : Measure (InfiniteAdelicGroupPoints F G)} [μinf.IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]

/-- **The sum of the traces of a family of summands at the tests `heckeAdelicTest`.** If the
traces of the compressions of `R(f)`, `f = heckeAdelicTest …`, to the summands `P i` have sum
`t`, then so has the family
`c_i · tr σ_i(finf ∘ einf) · ∏_{p ∈ T₀} Θ_{i,p}(fs₀ p) · ∏_{x ∈ T} χ_{i,x}(h x)` indexed by the
summands with a line of fixed vectors at every place off `T₀`. The archimedean operators are
of trace class by Harish-Chandra's theorem, taken as a hypothesis. -/
theorem hasSum_summandTraces_heckeAdelicTest
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (P i)]
    (D : ∀ i, SummandFactorization hG U hU μp μinf (P i))
    (T₀ : Finset (Langlands.Global.FinitePlace F))
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints F G (.inr p))) = 1)
    (hdich : ∀ i, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1)
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (finf : SmoothCompactKernel F n)
    (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ T₀})
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x))
    (hf : Integrable (heckeAdelicTest einf U hU μp T₀ fs₀ finf T h)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hRP : ∀ i, IsTraceClass (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L
        canonicalIntegratedAction F G hG (heckeAdelicTest einf U hU μp T₀ fs₀ finf T h) hf ∘L
        (P i).subtypeL))
    (t : ℂ)
    (hsum : HasSum (fun i => operatorTrace (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L
        canonicalIntegratedAction F G hG (heckeAdelicTest einf U hU μp T₀ fs₀ finf T h) hf ∘L
        (P i).subtypeL)) t) :
    HasSum (fun i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} =>
      ((D i.1).c : ℂ) * operatorTrace ((D i.1).archimedeanOperator einf finf) *
        (∏ p ∈ T₀, Character.distribution (μp p) ((D i.1).ρ p) ((D i.1).admissible p) (fs₀ p)) *
        ∏ x ∈ T, (D i.1).heckeCharacter x (i.2 x x.2) (h x)) t :=
  hasSum_summandTraces_heckeTestFamily P D T₀ hvol hdich T h (fun x => finf.val.val (einf x))
    (ArchimedeanUnitary.integrable_smoothCompactKernel_comp einf μinf finf)
    (fun i => (D i).isTraceClass_archimedeanOperator einf htc finf) fs₀
    (heckeAdelicTest einf U hU μp T₀ fs₀ finf T h) (fun _ => rfl) hf hRP t hsum

end OneGroup

section TwoGroups

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
  {G₁ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G₁.X.left]
  [LocallyOfFiniteType G₁.X.hom] {hG₁ : IsConnectedReductive G₁}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G₁ (.inr v))]
  {U₁ : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G₁ (.inr v))}
  {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints F G₁ (.inr v)))}
  {μp₁ : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G₁ (.inr v))}
  [∀ v, (μp₁ v).IsHaarMeasure]
  {μinf₁ : Measure (InfiniteAdelicGroupPoints F G₁)} [μinf₁.IsHaarMeasure]
  (einf₁ : InfiniteAdelicGroupPoints F G₁ ≃ₜ* InfiniteAdelicGL F n)
  {G₂ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G₂.X.left]
  [LocallyOfFiniteType G₂.X.hom] {hG₂ : IsConnectedReductive G₂}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G₂ (.inr v))]
  {U₂ : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G₂ (.inr v))}
  {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints F G₂ (.inr v)))}
  {μp₂ : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G₂ (.inr v))}
  [∀ v, (μp₂ v).IsHaarMeasure]
  {μinf₂ : Measure (InfiniteAdelicGroupPoints F G₂)} [μinf₂.IsHaarMeasure]
  (einf₂ : InfiniteAdelicGroupPoints F G₂ ≃ₜ* InfiniteAdelicGL F n)

/-- **Fibres of two families of automorphic summands with proportional traces at Hecke
tests.** Assume the separation of archimedean characters in summable families (`harch`) and
Harish-Chandra's trace class theorem for `GL_n(F ⊗ ℝ)` (`htc`). Let `P₁ i` be irreducible
summands of `L²([G₁])` and `P₂ j` irreducible summands of `L²([G₂])` with factorization data.
Let `T₀` be a finite set of finite places off which the
local groups of `G₁` and `G₂` are identified by isomorphisms `e x` preserving the Haar
measures and the subgroups `U`, the subgroups have volume one, and the fixed vectors of the
local components have dimension `0` or `1`; let the archimedean charts carry the Haar measures
to the same measure on `GL_n(F ⊗ ℝ)`. Suppose that for every archimedean test `finf`, every
finite set `T` of places off `T₀` and all Hecke elements `h x` of `G₂`, the tests
`f₂ = heckeAdelicTest … fs₂ finf T h` on `G₂` and `f₁ = heckeAdelicTest … fs₁ finf T (e^* h)`
on `G₁` are integrable, the compressions of `R(f₁)` to the `P₁ i` and of `R(f₂)` to the `P₂ j`
are of trace class with traces summing to `tr R(f₁)` and `tr R(f₂)`, and
`tr R(f₁) = cGT · tr R(f₂)`.

Then for every `i₀` in the first family with lines of fixed vectors off `T₀` there is a
complex number `s` which is the sum of `c_i · ∏_{p ∈ T₀} Θ_{i,p}(fs₁ p)` over the `i` with the
Hecke characters and the archimedean component of `i₀`, and the sum of
`cGT · c_j · ∏_{p ∈ T₀} Θ_{j,p}(fs₂ p)` over the `j` of the second family with the same Hecke
characters (through `e`) and archimedean component. -/
theorem exists_hasSum_heckeArchimedeanFibre
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hμ : μinf₁.map einf₁ = μinf₂.map einf₂)
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G₁)))
    [∀ i, CompleteSpace (P₁ i)]
    (D₁ : ∀ i, SummandFactorization hG₁ U₁ hU₁ μp₁ μinf₁ (P₁ i))
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G₂)))
    [∀ j, CompleteSpace (P₂ j)]
    (D₂ : ∀ j, SummandFactorization hG₂ U₂ hU₂ μp₂ μinf₂ (P₂ j))
    (T₀ : Finset (Langlands.Global.FinitePlace F))
    (hvol₁ : ∀ p ∉ T₀, μp₁ p (U₁ p : Set (PlaceGroupPoints F G₁ (.inr p))) = 1)
    (hdich₁ : ∀ i, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1)
    (hvol₂ : ∀ p ∉ T₀, μp₂ p (U₂ p : Set (PlaceGroupPoints F G₂ (.inr p))) = 1)
    (hdich₂ : ∀ j, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 1)
    (e : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      PlaceGroupPoints F G₁ (.inr x.1) ≃ₜ* PlaceGroupPoints F G₂ (.inr x.1))
    (he : ∀ x, MeasurePreserving (e x) (μp₁ x) (μp₂ x))
    (hKL : ∀ (x : {p : Langlands.Global.FinitePlace F // p ∉ T₀})
      (y : PlaceGroupPoints F G₁ (.inr x.1)), y ∈ U₁ x ↔ e x y ∈ U₂ x)
    (fs₁ : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G₁ (.inr p)))
    (fs₂ : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G₂ (.inr p)))
    (cGT : ℂ)
    (hcmp : ∀ (finf : SmoothCompactKernel F n)
      (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ T₀})
      (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
        Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x)),
      ∃ (hf₁ : Integrable (heckeAdelicTest einf₁ U₁ hU₁ μp₁ T₀ fs₁ finf T fun x =>
            Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
              (hU₂ x) (he x) (hKL x) (h x))
          (Measure.haar : Measure (AdelicGroupPoints F G₁)))
        (hf₂ : Integrable (heckeAdelicTest einf₂ U₂ hU₂ μp₂ T₀ fs₂ finf T h)
          (Measure.haar : Measure (AdelicGroupPoints F G₂))),
        (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₁ hG₁ _ hf₁ ∘L
            (P₁ i).subtypeL)) ∧
        HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
            ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₁ hG₁ _ hf₁ ∘L
              (P₁ i).subtypeL))
          (operatorTrace (canonicalIntegratedAction F G₁ hG₁ _ hf₁)) ∧
        (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₂ hG₂ _ hf₂ ∘L
            (P₂ j).subtypeL)) ∧
        HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
            ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₂ hG₂ _ hf₂ ∘L
              (P₂ j).subtypeL))
          (operatorTrace (canonicalIntegratedAction F G₂ hG₂ _ hf₂)) ∧
        operatorTrace (canonicalIntegratedAction F G₁ hG₁ _ hf₁) =
          cGT * operatorTrace (canonicalIntegratedAction F G₂ hG₂ _ hf₂))
    (i₀ : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1}) :
    ∃ s : ℂ,
      HasSum (fun i : {i : {i : I // ∀ p ∉ T₀,
            Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
            ((D₁ i.1).heckeCharacter x (i.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x)) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
          ArchimedeanUnitary.UnitarilyEquivalent ((D₁ i.1).archimedeanTransport einf₁)
            ((D₁ i₀.1).archimedeanTransport einf₁)} =>
        ((D₁ i.1.1).c : ℂ) * ∏ p ∈ T₀, Character.distribution (μp₁ p) ((D₁ i.1.1).ρ p)
          ((D₁ i.1.1).admissible p) (fs₁ p)) s ∧
      HasSum (fun j : {j : {j : J // ∀ p ∉ T₀,
            Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
            (D₂ j.1).heckeCharacter x (j.2 x x.2) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
          ArchimedeanUnitary.UnitarilyEquivalent ((D₂ j.1).archimedeanTransport einf₂)
            ((D₁ i₀.1).archimedeanTransport einf₁)} =>
        cGT * (((D₂ j.1.1).c : ℂ) * ∏ p ∈ T₀, Character.distribution (μp₂ p)
          ((D₂ j.1.1).ρ p) ((D₂ j.1.1).admissible p) (fs₂ p))) s := by
  refine heckeArchimedeanFibreSeparation_two harch (μinf₂.map einf₂)
    (R := fun x : {p : Langlands.Global.FinitePlace F // p ∉ T₀} =>
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x))
    (fun (i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1}) x =>
      ((D₁ i.1).heckeCharacter x (i.2 x x.2)).comp
        (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
          (hU₂ x) (he x) (hKL x)))
    (fun (j : {j : J // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 1}) x =>
      (D₂ j.1).heckeCharacter x (j.2 x x.2))
    (fun i => (D₁ i.1).H) (fun j => (D₂ j.1).H)
    (fun i => (D₁ i.1).archimedeanTransport einf₁)
    (fun j => (D₂ j.1).archimedeanTransport einf₂)
    (fun i f => (D₁ i.1).archimedeanOperator einf₁ f)
    (fun j f => (D₂ j.1).archimedeanOperator einf₂ f)
    (fun i => ((D₁ i.1).c : ℂ) * ∏ p ∈ T₀, Character.distribution (μp₁ p) ((D₁ i.1).ρ p)
      ((D₁ i.1).admissible p) (fs₁ p))
    (fun j => cGT * (((D₂ j.1).c : ℂ) * ∏ p ∈ T₀, Character.distribution (μp₂ p)
      ((D₂ j.1).ρ p) ((D₂ j.1).admissible p) (fs₂ p)))
    (fun i => (D₁ i.1).isIrreducibleUnitaryRepresentation_archimedeanTransport einf₁)
    (fun j => (D₂ j.1).isIrreducibleUnitaryRepresentation_archimedeanTransport einf₂)
    (fun i f => by
      rw [← hμ]
      exact (D₁ i.1).isIntegratedOperator_archimedeanOperator einf₁ f)
    (fun j f => (D₂ j.1).isIntegratedOperator_archimedeanOperator einf₂ f)
    ?_ ?_ ?_ ?_ i₀
  · intro x h
    exact ⟨_, fun i => (D₁ i.1).norm_heckeCharacter_le x (i.2 x x.2) _⟩
  · intro x h
    exact ⟨_, fun j => (D₂ j.1).norm_heckeCharacter_le x (j.2 x x.2) h⟩
  · intro x h
    refine ⟨star h, fun i => ?_, fun j => (D₂ j.1).heckeCharacter_star x (j.2 x x.2) h⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Hecke.HeckeAlgebra.Corner.pullback_star]
    exact (D₁ i.1).heckeCharacter_star x (i.2 x x.2) _
  · intro finf T h
    obtain ⟨hf₁, hf₂, hRP₁, hsum₁, hRP₂, hsum₂, htr⟩ := hcmp finf T h
    have h1 := hasSum_summandTraces_heckeAdelicTest einf₁ htc P₁ D₁ T₀ hvol₁ hdich₁ fs₁ finf T
      _ hf₁ hRP₁ _ hsum₁
    have h2 := (hasSum_summandTraces_heckeAdelicTest einf₂ htc P₂ D₂ T₀ hvol₂ hdich₂ fs₂ finf T
      h hf₂ hRP₂ _ hsum₂).mul_left cGT
    rw [← htr] at h2
    refine ⟨operatorTrace (canonicalIntegratedAction F G₁ hG₁ _ hf₁), ?_, ?_⟩
    · refine Eq.mp (congrArg (fun g => HasSum g _) (funext fun i => ?_)) h1
      simp only [AlgHom.comp_apply]
      ring
    · refine Eq.mp (congrArg (fun g => HasSum g _) (funext fun j => ?_)) h2
      ring

/-- **Equality of the fibre sums of local characters.** In the situation of
`exists_hasSum_heckeArchimedeanFibre` (including the archimedean separation `harch` and trace
class `htc` hypotheses), suppose moreover that all constants of the first family
equal one nonzero `c₁` and that `cGT` times every constant of the second family is `c₁`. Then
the sum of `∏_{p ∈ T₀} Θ_{i,p}(fs₁ p)` over the fibre of `i₀` in the first family equals the
sum of `∏_{p ∈ T₀} Θ_{j,p}(fs₂ p)` over the matching fibre in the second family. -/
theorem tsum_heckeArchimedeanFibre_eq
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hμ : μinf₁.map einf₁ = μinf₂.map einf₂)
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G₁)))
    [∀ i, CompleteSpace (P₁ i)]
    (D₁ : ∀ i, SummandFactorization hG₁ U₁ hU₁ μp₁ μinf₁ (P₁ i))
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G₂)))
    [∀ j, CompleteSpace (P₂ j)]
    (D₂ : ∀ j, SummandFactorization hG₂ U₂ hU₂ μp₂ μinf₂ (P₂ j))
    (T₀ : Finset (Langlands.Global.FinitePlace F))
    (hvol₁ : ∀ p ∉ T₀, μp₁ p (U₁ p : Set (PlaceGroupPoints F G₁ (.inr p))) = 1)
    (hdich₁ : ∀ i, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1)
    (hvol₂ : ∀ p ∉ T₀, μp₂ p (U₂ p : Set (PlaceGroupPoints F G₂ (.inr p))) = 1)
    (hdich₂ : ∀ j, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 1)
    (e : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      PlaceGroupPoints F G₁ (.inr x.1) ≃ₜ* PlaceGroupPoints F G₂ (.inr x.1))
    (he : ∀ x, MeasurePreserving (e x) (μp₁ x) (μp₂ x))
    (hKL : ∀ (x : {p : Langlands.Global.FinitePlace F // p ∉ T₀})
      (y : PlaceGroupPoints F G₁ (.inr x.1)), y ∈ U₁ x ↔ e x y ∈ U₂ x)
    (fs₁ : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G₁ (.inr p)))
    (fs₂ : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G₂ (.inr p)))
    (cGT : ℂ)
    (hcmp : ∀ (finf : SmoothCompactKernel F n)
      (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ T₀})
      (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
        Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x)),
      ∃ (hf₁ : Integrable (heckeAdelicTest einf₁ U₁ hU₁ μp₁ T₀ fs₁ finf T fun x =>
            Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
              (hU₂ x) (he x) (hKL x) (h x))
          (Measure.haar : Measure (AdelicGroupPoints F G₁)))
        (hf₂ : Integrable (heckeAdelicTest einf₂ U₂ hU₂ μp₂ T₀ fs₂ finf T h)
          (Measure.haar : Measure (AdelicGroupPoints F G₂))),
        (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₁ hG₁ _ hf₁ ∘L
            (P₁ i).subtypeL)) ∧
        HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
            ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₁ hG₁ _ hf₁ ∘L
              (P₁ i).subtypeL))
          (operatorTrace (canonicalIntegratedAction F G₁ hG₁ _ hf₁)) ∧
        (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₂ hG₂ _ hf₂ ∘L
            (P₂ j).subtypeL)) ∧
        HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
            ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G₂ hG₂ _ hf₂ ∘L
              (P₂ j).subtypeL))
          (operatorTrace (canonicalIntegratedAction F G₂ hG₂ _ hf₂)) ∧
        operatorTrace (canonicalIntegratedAction F G₁ hG₁ _ hf₁) =
          cGT * operatorTrace (canonicalIntegratedAction F G₂ hG₂ _ hf₂))
    (i₀ : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1})
    (c₁ : ℂ) (hc₁ : c₁ ≠ 0) (hD₁ : ∀ i, ((D₁ i).c : ℂ) = c₁)
    (hD₂ : ∀ j, cGT * ((D₂ j).c : ℂ) = c₁) :
    ∑' i : {i : {i : I // ∀ p ∉ T₀,
            Module.finrank ℂ (fixedVectors ((D₁ i).ρ p) (U₁ p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
            ((D₁ i.1).heckeCharacter x (i.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x)) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
          ArchimedeanUnitary.UnitarilyEquivalent ((D₁ i.1).archimedeanTransport einf₁)
            ((D₁ i₀.1).archimedeanTransport einf₁)},
        ∏ p ∈ T₀, Character.distribution (μp₁ p) ((D₁ i.1.1).ρ p)
          ((D₁ i.1.1).admissible p) (fs₁ p) =
      ∑' j : {j : {j : J // ∀ p ∉ T₀,
            Module.finrank ℂ (fixedVectors ((D₂ j).ρ p) (U₂ p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
            (D₂ j.1).heckeCharacter x (j.2 x x.2) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x)
                  (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
          ArchimedeanUnitary.UnitarilyEquivalent ((D₂ j.1).archimedeanTransport einf₂)
            ((D₁ i₀.1).archimedeanTransport einf₁)},
        ∏ p ∈ T₀, Character.distribution (μp₂ p) ((D₂ j.1.1).ρ p)
          ((D₂ j.1.1).admissible p) (fs₂ p) := by
  obtain ⟨s, h1, h2⟩ := exists_hasSum_heckeArchimedeanFibre einf₁ einf₂ harch htc hμ P₁ D₁ P₂
    D₂ T₀ hvol₁ hdich₁ hvol₂ hdich₂ e he hKL fs₁ fs₂ cGT hcmp i₀
  have e1 := h1.tsum_eq
  have e2 := h2.tsum_eq
  simp only [hD₁] at e1
  simp only [← mul_assoc, hD₂] at e2
  rw [tsum_mul_left] at e1 e2
  exact mul_left_cancel₀ hc₁ (e1.trans e2.symm)

end TwoGroups

end Langlands.TraceFormula
