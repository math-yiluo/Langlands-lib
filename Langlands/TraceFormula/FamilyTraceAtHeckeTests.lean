import Langlands.TraceFormula.SummandFactorization

/-!
# The sum of the traces of a family of summands at Hecke tests

Let `P i` be a family of irreducible summands of `L²([G])` with factorization data `D i`
(`SummandFactorization`), and let `f` be a restricted tensor product test function whose
factors off a finite set `T₀` of finite places are Hecke elements. If the traces of the
compressions of `R(f)` to the `P i` have a sum, then the same sum is attained by the family
`c_i · tr σ_i(f_∞) · ∏_{p ∈ T₀} Θ_{i,p}(f_p) · ∏_{p ∈ S \ T₀} χ_{i,p}(h_p)` indexed by the
summands whose local components have a line of fixed vectors at every place off `T₀`. See the
paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

universe uI

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints F G)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
open Classical in
/-- **The sum of the traces of a family of summands at Hecke tests.** Let `T₀ ⊆ S` be finite
sets of finite places such that for `p ∉ T₀` the subgroup `U p` has volume one and the
`U p`-fixed vectors of the local components at `p` of all summands `P i` have dimension `0` or
`1`. Let `f` be a restricted tensor product whose factors at `p ∈ S \ T₀` are Hecke elements
`h p`. If the traces of the compressions of `R(f)` to the summands have sum `t`, then the
family `c_i · tr σ_i(f_∞) · ∏_{p ∈ T₀} Θ_{i,p}(f_p) · ∏_{p ∈ S \ T₀} χ_{i,p}(h_p)`, indexed by
the summands with a line of fixed vectors at every `p ∉ T₀`, has sum `t`. -/
theorem hasSum_summandTraces_heckeTests
    {I : Type uI} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (P i)]
    (D : ∀ i, SummandFactorization hG U hU μp μinf (P i))
    (T₀ S : Finset (Langlands.Global.FinitePlace F)) (hTS : T₀ ⊆ S)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints F G (.inr p))) = 1)
    (hdich : ∀ i, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1)
    (h : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : ∀ i, IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf (D i).σ (D i).norm_σ
        (D i).measurable_σ finf hfinf))
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hfs : ∀ p ∈ S, p ∉ T₀ → fs p = Character.cornerTestFunction (μp p) (U p) (hU p) (h p))
    (f : AdelicGroupPoints F G → ℂ)
    (hfdef : ∀ x, f x =
      {y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}.indicator
        (fun y => finf (infinite F G y) * ∏ p ∈ S, fs p (atPlace F G (.inr p) y)) x)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hRP : ∀ i, IsTraceClass (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L
        (P i).subtypeL))
    (t : ℂ)
    (hsum : HasSum (fun i => operatorTrace (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L
        (P i).subtypeL)) t) :
    HasSum (fun i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} =>
      ((D i.1).c : ℂ) *
        operatorTrace (Langlands.Analysis.integratedIsometricAction μinf (D i.1).σ
          (D i.1).norm_σ (D i.1).measurable_σ finf hfinf) *
        (∏ p ∈ T₀, Character.distribution (μp p) ((D i.1).ρ p) ((D i.1).admissible p) (fs p)) *
        ∏ p ∈ (S \ T₀).attach,
          (D i.1).heckeCharacter p (i.2 p (Finset.mem_sdiff.mp p.2).2) (h p)) t := by
  have key : ∀ i, operatorTrace (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L
        (P i).subtypeL) =
      if hl : ∀ p ∉ T₀,
          Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1 then
        ((D i).c : ℂ) *
          operatorTrace (Langlands.Analysis.integratedIsometricAction μinf (D i).σ
            (D i).norm_σ (D i).measurable_σ finf hfinf) *
          (∏ p ∈ T₀, Character.distribution (μp p) ((D i).ρ p) ((D i).admissible p) (fs p)) *
          ∏ p ∈ (S \ T₀).attach,
            (D i).heckeCharacter p (hl p (Finset.mem_sdiff.mp p.2).2) (h p)
      else 0 := fun i =>
    (D i).operatorTrace_compression_heckeTests T₀ S hTS hvol (hdich i) h finf hfinf (hσf i) fs
      hfs f hfdef hf (hRP i)
  have hsum' := hsum
  simp_rw [key] at hsum'
  have hsub := (hasSum_subtype_iff_of_support_subset
    (s := {i : I | ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1}) (by
    intro i hi
    simp only [Function.mem_support, ne_eq, dite_eq_right_iff, not_forall] at hi
    exact hi.choose)).mpr hsum'
  refine Eq.mp (congrArg (fun g : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} → ℂ => HasSum g t)
    (funext fun i => ?_)) hsub
  change dite _ _ _ = _
  rw [dite_eq_left_of_eq_true (eq_true i.2)]

open Classical in
/-- The family of local test functions equal to `fs₀ p` at the places `p ∈ T₀` and to the
function of the Hecke element `h p` at the places `p ∉ T₀`. -/
def heckeTestFamily (U : ∀ v : Langlands.Global.FinitePlace F,
      OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (T₀ : Finset (Langlands.Global.FinitePlace F))
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x))
    (p : Langlands.Global.FinitePlace F) : SchwartzBruhat (PlaceGroupPoints F G (.inr p)) :=
  if hp : p ∈ T₀ then fs₀ p else Character.cornerTestFunction (μp p) (U p) (hU p) (h ⟨p, hp⟩)

omit [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem heckeTestFamily_of_mem (T₀ : Finset (Langlands.Global.FinitePlace F))
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x))
    {p : Langlands.Global.FinitePlace F} (hp : p ∈ T₀) :
    heckeTestFamily U hU μp T₀ fs₀ h p = fs₀ p := by
  simp only [heckeTestFamily, hp, ↓reduceDIte]

omit [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem heckeTestFamily_of_notMem (T₀ : Finset (Langlands.Global.FinitePlace F))
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x))
    {p : Langlands.Global.FinitePlace F} (hp : p ∉ T₀) :
    heckeTestFamily U hU μp T₀ fs₀ h p =
      Character.cornerTestFunction (μp p) (U p) (hU p) (h ⟨p, hp⟩) := by
  simp only [heckeTestFamily, hp, ↓reduceDIte]

omit [μinf.IsHaarMeasure] in
open Classical in
/-- **The sum of the traces of a family of summands at Hecke tests, indexed by the places off
`T₀`.** The variant of `hasSum_summandTraces_heckeTests` in which the Hecke elements `h x` are
indexed by the finite places `x ∉ T₀`, the test function has the factors `fs₀ p` at `p ∈ T₀`
and the functions of the `h x` at the places `x` of a finite set `T` of places off `T₀`, and
the product of Hecke characters runs over `T`. -/
theorem hasSum_summandTraces_heckeTestFamily
    {I : Type uI} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [∀ i, CompleteSpace (P i)]
    (D : ∀ i, SummandFactorization hG U hU μp μinf (P i))
    (T₀ : Finset (Langlands.Global.FinitePlace F))
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints F G (.inr p))) = 1)
    (hdich : ∀ i, ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 0 ∨
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1)
    (T : Finset {p : Langlands.Global.FinitePlace F // p ∉ T₀})
    (h : ∀ x : {p : Langlands.Global.FinitePlace F // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : ∀ i, IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf (D i).σ (D i).norm_σ
        (D i).measurable_σ finf hfinf))
    (fs₀ : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (f : AdelicGroupPoints F G → ℂ)
    (hfdef : ∀ x, f x =
      {y : AdelicGroupPoints F G | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
          atPlace F G (.inr p) y ∈ U p}.indicator
        (fun y => finf (infinite F G y) *
          ∏ p ∈ T₀ ∪ T.map (Function.Embedding.subtype _),
            heckeTestFamily U hU μp T₀ fs₀ h p (atPlace F G (.inr p) y)) x)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hRP : ∀ i, IsTraceClass (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L
        (P i).subtypeL))
    (t : ℂ)
    (hsum : HasSum (fun i => operatorTrace (E := (P i : Submodule ℂ _))
      ((P i).orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L
        (P i).subtypeL)) t) :
    HasSum (fun i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} =>
      ((D i.1).c : ℂ) *
        operatorTrace (Langlands.Analysis.integratedIsometricAction μinf (D i.1).σ
          (D i.1).norm_σ (D i.1).measurable_σ finf hfinf) *
        (∏ p ∈ T₀, Character.distribution (μp p) ((D i.1).ρ p) ((D i.1).admissible p) (fs₀ p)) *
        ∏ x ∈ T, (D i.1).heckeCharacter x (i.2 x x.2) (h x)) t := by
  let h' : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) := fun p =>
    if hp : p ∈ T₀ then 0 else h ⟨p, hp⟩
  have hmain := hasSum_summandTraces_heckeTests P D T₀
    (T₀ ∪ T.map (Function.Embedding.subtype _)) Finset.subset_union_left hvol hdich h' finf
    hfinf hσf (heckeTestFamily U hU μp T₀ fs₀ h)
    (fun p _ hp => by
      rw [heckeTestFamily_of_notMem T₀ fs₀ h hp]
      simp only [h', hp, ↓reduceDIte])
    f hfdef hf hRP t hsum
  refine Eq.mp (congrArg (fun g : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} → ℂ => HasSum g t)
    (funext fun i => ?_)) hmain
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [heckeTestFamily_of_mem T₀ fs₀ h hp]
  · refine Finset.prod_bij (fun p _ => ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩) ?_ ?_ ?_ ?_
    · intro p _
      have hp := (Finset.mem_sdiff.mp p.2)
      rcases Finset.mem_union.mp hp.1 with h1 | h1
      · exact absurd h1 hp.2
      · obtain ⟨x, hx, hxp⟩ := Finset.mem_map.mp h1
        have : x = ⟨p.1, hp.2⟩ := Subtype.ext hxp
        rw [← this]
        exact hx
    · intro p _ q _ hpq
      exact Subtype.ext (congrArg
        (fun y : {p : Langlands.Global.FinitePlace F // p ∉ T₀} => y.1) hpq)
    · intro x hx
      refine ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩), x.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro p _
      have hp := (Finset.mem_sdiff.mp p.2).2
      simp only [h', hp, ↓reduceDIte]

end Langlands.TraceFormula
