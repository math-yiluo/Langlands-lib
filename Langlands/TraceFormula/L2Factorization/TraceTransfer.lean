import Langlands.TraceFormula.L2Factorization.Spherical
import Langlands.TraceFormula.RestrictedTensor.Split

/-!
# The trace of the restricted product operator on an irreducible summand

Let `P ≤ L²([G])` be an irreducible summand and `S` a finite set of finite places. By the
splitting `RestrictedTensor.exists_uniformTailSplit_box`, the integrated operator `R(f)` of the
restricted product test function `f = restrictedTest U finf fs S` is
`(∏_{q ∈ S} R(fs q)) ∘ R_∞(finf) ∘ κ · E_S`, with `E_S` the orthogonal projection onto
`tailFixed U S` and `κ > 0` independent of `S ⊇ Ebad`; for every `C ⊆ G(F_∞)` with
`0 < μinf C < ∞`, `κ` is the volume of the box `{g | g_∞ ∈ C, g_v ∈ U v for all v}` divided by
`μinf C · ∏_{p ∈ Ebad} μp p (U p)` (`exists_restrictedTest_split_box`). Hence
`R(f)` maps `P` into `P ⊓ tailFixed U S`, and the trace of its compression to `P` is `κ` times
the trace of the compression of `R_∞(finf) ∘ ∏_{q ∈ S} R(fs q)` to `P ⊓ tailFixed U S`, which
the trace induction evaluates (`exists_trace_restrictedTest_box`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

universe uH uA

section Generic

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Trace of a compression with range in a smaller subspace.** If `Y` maps `P` into a closed
`E ≤ P` and its compression to `P` is trace class, then so is its compression to `E`, with the
same trace. -/
theorem trace_compression_of_mapsTo (P E : Submodule ℂ H) [CompleteSpace P] [CompleteSpace E]
    (hEP : E ≤ P) (Y : H →L[ℂ] H) (hY : ∀ x ∈ P, Y x ∈ E)
    (htc : IsTraceClass (P.orthogonalProjectionOnto ∘L Y ∘L P.subtypeL)) :
    IsTraceClass (E.orthogonalProjectionOnto ∘L Y ∘L E.subtypeL) ∧
      operatorTrace (P.orthogonalProjectionOnto ∘L Y ∘L P.subtypeL) =
        operatorTrace (E.orthogonalProjectionOnto ∘L Y ∘L E.subtypeL) := by
  let A : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L Y ∘L P.subtypeL
  let Q : P →L[ℂ] E := E.orthogonalProjectionOnto ∘L P.subtypeL
  let I : E →L[ℂ] P := (Submodule.inclusion hEP).mkContinuous 1 fun x => by simp
  have hI : ∀ x : E, ((I x : P) : H) = x := fun x => rfl
  have hAx : ∀ x : P, A x = ⟨Y x, hEP (hY x x.2)⟩ := fun x =>
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := P) ⟨Y x, hEP (hY x x.2)⟩
  have hEx : ∀ z : H, z ∈ E → (E.orthogonalProjectionOnto z : H) = z := fun z hz =>
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := E) ⟨z, hz⟩)
  obtain ⟨h1, -, h2⟩ := operatorTraceCyclicity.{uH, uH} P E A Q I htc
  obtain ⟨-, -, h3⟩ := operatorTraceCyclicity.{uH, uH} P P A (I.comp Q)
    (ContinuousLinearMap.id ℂ P) htc
  have hIQA : (I.comp Q).comp A = A := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change ((I (Q (A x)) : P) : H) = (A x : H)
    rw [hI, hAx]
    exact hEx _ (hY x x.2)
  have hcomp : (Q.comp A).comp I = E.orthogonalProjectionOnto ∘L Y ∘L E.subtypeL := by
    refine ContinuousLinearMap.ext fun x => ?_
    change E.orthogonalProjectionOnto ((A (I x) : P) : H) = E.orthogonalProjectionOnto (Y x)
    rw [hAx]
    rfl
  rw [hIQA, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h3
  rw [hcomp] at h1 h2
  exact ⟨h1, by rw [h2]; exact h3⟩

/-- An integrated isometric action preserves every closed invariant subspace. -/
theorem integratedIsometricAction_mapsTo {Γ : Type uA} [Group Γ] [MeasurableSpace Γ]
    (ν : Measure Γ) (π : Γ →* (H →L[ℂ] H))
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) ν) (f : Γ → ℂ) (hf : Integrable f ν)
    (Q : Submodule ℂ H) [Q.HasOrthogonalProjection] (hQ : ∀ g, ∀ x ∈ Q, π g x ∈ Q) :
    ∀ x ∈ Q, Analysis.integratedIsometricAction ν π hn hm f hf x ∈ Q := by
  apply mapsTo_of_commute_starProjection Q
  intro x
  have hc : Commute Q.starProjection (Analysis.integratedIsometricAction ν π hn hm f hf) :=
    Analysis.commute_integratedIsometricAction ν π hn hm f hf Q.starProjection fun g =>
      ContinuousLinearMap.ext fun y =>
        IsotypicTrace.starProjection_commute π hπ Q g (hQ g) (hQ g⁻¹) y
  exact (congrArg (fun T : H →L[ℂ] H => T x) hc.eq).symm

end Generic

section Adelic

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

/-- The restricted product test function of the target statement:
`f(y) = 1[y_p ∈ U p for all p ∉ S] · finf(y_∞) · ∏_{p ∈ S} fs p (y_p)`. -/
def restrictedTest (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (S : Finset (Langlands.Global.FinitePlace F)) : AdelicGroupPoints F G → ℂ :=
  fun x => {y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}.indicator
    (fun y => finf (infinite F G y) * ∏ p ∈ S, fs p (atPlace F G (.inr p) y)) x

variable {F G}

/-- **The splitting of the restricted product operator.** If `μp p (U p) = 1` for `p ∉ Ebad`,
there is `κ > 0` such that for every finite set `S ⊇ Ebad` of finite places the integrated
operator of `restrictedTest U finf fs S` on `L²([G])` is
`(∏_{q ∈ S} R(fs q)) ∘ R_∞(finf) ∘ κ · E_S`, with `E_S` the orthogonal projection onto
`tailFixed U S`. This is `RestrictedTensor.exists_uniformTailSplit` for the right regular
representation. -/
theorem exists_restrictedTest_split (hG : IsConnectedReductive G)
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (restrictedTest F G U finf fs S)
          (Measure.haar : Measure (AdelicGroupPoints F G))),
        canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf =
          (S.toList.map fun q => RestrictedTensor.heckeOperator (μp q) (Rb F G hG)
              (ofPlace F G (.inr q)) (norm_Rb F G hG) (continuous_αq F G hG q) (fs q)).prod ∘L
            (Analysis.integratedIsometricAction μinf (αinf F G hG)
                (fun _ y => norm_Rb F G hG _ y)
                (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf ∘L
              ((κ : ℂ) • (tailFixed F G hG U S).starProjection)) := by
  classical
  obtain ⟨κ, hκ, hsplit⟩ := RestrictedTensor.exists_uniformTailSplit.{0, 0} U hU hUint hii μp
    μinf Measure.haar Ebad hμU
  refine ⟨κ, hκ, fun S hS finf hfinf fs hf => ?_⟩
  have hfun : restrictedTest F G U finf fs S = fun g => finf (infinite F G g) *
      (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : AdelicGroupPoints F G | ∀ v, v ∉ S → atPlace F G (.inr v) g' ∈ U v}
        (fun _ => (1 : ℂ)) g := by
    funext g
    have hprod : (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) =
        ∏ p ∈ S, fs p (atPlace F G (.inr p) g) :=
      Finset.prod_coe_sort S (fun p => fs p (atPlace F G (.inr p) g))
    rw [hprod]
    simp only [restrictedTest, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hf' : Integrable (fun g => finf (infinite F G g) *
      (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : AdelicGroupPoints F G | ∀ v, v ∉ S → atPlace F G (.inr v) g' ∈ U v}
        (fun _ => (1 : ℂ)) g) (Measure.haar : Measure (AdelicGroupPoints F G)) := hfun ▸ hf
  have key := hsplit S hS (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (Rb F G hG)
    (norm_Rb F G hG) (continuous_Rb F G hG) finf hfinf fs hf'
  have hlhs : canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf =
      Analysis.integratedIsometricAction Measure.haar (Rb F G hG) (norm_Rb F G hG)
        (fun x => (continuous_Rb F G hG x).aestronglyMeasurable) _ hf' := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [canonicalIntegratedAction_apply, Analysis.integratedIsometricAction_apply, hfun]
    rfl
  rw [hlhs]
  exact key

/-- **The splitting of the restricted product operator.** If `μp p (U p) = 1` for `p ∉ Ebad`,
there is `κ > 0` such that `Measure.haar {g | g_∞ ∈ C, g_v ∈ U v for all v} =
μinf C · ∏_{p ∈ Ebad} μp p (U p) · κ` for every set `C ⊆ G(F_∞)`, and for every finite set
`S ⊇ Ebad` of finite places the integrated operator of `restrictedTest U finf fs S` on `L²([G])`
is `(∏_{q ∈ S} R(fs q)) ∘ R_∞(finf) ∘ κ · E_S`, with `E_S` the orthogonal projection onto
`tailFixed U S`. This is `RestrictedTensor.exists_uniformTailSplit_box` for the right regular
representation. -/
theorem exists_restrictedTest_split_box (hG : IsConnectedReductive G)
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ C : Set (InfiniteAdelicGroupPoints F G),
        (Measure.haar : Measure (AdelicGroupPoints F G))
            {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
          μinf C * (∏ p ∈ Ebad, μp p (U p)) * ENNReal.ofReal κ) ∧
      ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (restrictedTest F G U finf fs S)
          (Measure.haar : Measure (AdelicGroupPoints F G))),
        canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf =
          (S.toList.map fun q => RestrictedTensor.heckeOperator (μp q) (Rb F G hG)
              (ofPlace F G (.inr q)) (norm_Rb F G hG) (continuous_αq F G hG q) (fs q)).prod ∘L
            (Analysis.integratedIsometricAction μinf (αinf F G hG)
                (fun _ y => norm_Rb F G hG _ y)
                (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf ∘L
              ((κ : ℂ) • (tailFixed F G hG U S).starProjection)) := by
  classical
  obtain ⟨κ, hκ, hbox, hsplit⟩ := RestrictedTensor.exists_uniformTailSplit_box.{0, 0} U hU hUint
    hii μp μinf Measure.haar Ebad hμU
  refine ⟨κ, hκ, hbox, fun S hS finf hfinf fs hf => ?_⟩
  have hfun : restrictedTest F G U finf fs S = fun g => finf (infinite F G g) *
      (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : AdelicGroupPoints F G | ∀ v, v ∉ S → atPlace F G (.inr v) g' ∈ U v}
        (fun _ => (1 : ℂ)) g := by
    funext g
    have hprod : (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) =
        ∏ p ∈ S, fs p (atPlace F G (.inr p) g) :=
      Finset.prod_coe_sort S (fun p => fs p (atPlace F G (.inr p) g))
    rw [hprod]
    simp only [restrictedTest, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hf' : Integrable (fun g => finf (infinite F G g) *
      (∏ p : S, fs p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : AdelicGroupPoints F G | ∀ v, v ∉ S → atPlace F G (.inr v) g' ∈ U v}
        (fun _ => (1 : ℂ)) g) (Measure.haar : Measure (AdelicGroupPoints F G)) := hfun ▸ hf
  have key := hsplit S hS (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (Rb F G hG)
    (norm_Rb F G hG) (continuous_Rb F G hG) finf hfinf fs hf'
  have hlhs : canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf =
      Analysis.integratedIsometricAction Measure.haar (Rb F G hG) (norm_Rb F G hG)
        (fun x => (continuous_Rb F G hG x).aestronglyMeasurable) _ hf' := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [canonicalIntegratedAction_apply, Analysis.integratedIsometricAction_apply, hfun]
    rfl
  rw [hlhs]
  exact key

set_option maxHeartbeats 1000000 in
/-- **The trace of the restricted product operator on an irreducible summand.** Let `P` be an
irreducible summand with a closed `G(F_∞)`-invariant `Winf` satisfying the isotypy hypothesis
`hisoinf`, local factors `ρq` with the isotypy hypothesis `hisoq`, and the occurrence
hypothesis `hocc`. Let `μp p (U p) = 1` for `p ∉ Ebad`, let `x₀ ∈ P` be nonzero and fixed by
`compactTail U E₀` with `E₀ ⊆ Ebad`, and let the double coset operators at the places `p ∉ Ebad`
act by scalars on the `U p`-fixed vectors of `P` (`hHecke`). Then there is `κ > 0` such that for
every finite set `S ⊇ Ebad`, every `μinf`-integrable `finf` and all Schwartz–Bruhat `fs` with
`f = restrictedTest U finf fs S` integrable and the compression of `R(f)` to `P` trace class,
`operatorTrace (R(f) on P) = κ · operatorTrace (R_∞(finf) on Winf) · ∏_{q ∈ S} Θ_{ρq q}(fs q)`,
for the Library's chosen-basis `operatorTrace` (the compression of `R_∞(finf)` to `Winf` is not
assumed trace class). -/
theorem exists_trace_restrictedTest (hG : IsConnectedReductive G)
    [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (Winf : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [CompleteSpace Winf] (hWinf : ∀ g, ∀ x ∈ Winf, αinf F G hG g x ∈ Winf)
    (hisoinf : ∀ (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
      [CompleteSpace E] (hE : ∀ g, ∀ x ∈ E, αinf F G hG g x ∈ E),
      E ≠ ⊥ → E ≤ P → IrredUnder E (Set.range (αinf F G hG)) →
      ∃ U : E ≃ₗᵢ[ℂ] Winf, ∀ g x, U (restrictAction (αinf F G hG) E hE g x) =
        restrictAction (αinf F G hG) Winf hWinf g (U x))
    {V : Langlands.Global.FinitePlace F → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    (ρq : ∀ q, Representation ℂ (PlaceGroupPoints F G (.inr q)) (V q))
    (hρq : ∀ q, IsAdmissible (ρq q))
    (hisoq : ∀ q (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr q)) V'), IsSmooth ρ' → ρ'.IsIrreducible →
      ∀ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
        LinearMap.range j ≤ P → (∀ y x, j (ρ' y x) = αq F G hG q y (j x)) →
        ∃ e : V' ≃ₗ[ℂ] V q, ∀ y x, e (ρ' y x) = ρq q y (e x))
    (hocc : ∀ (p : Langlands.Global.FinitePlace F) (l : List (Langlands.Global.FinitePlace F)),
      p ∉ l → ∀ (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
        [CompleteSpace E], E ≠ ⊥ → E ≤ P →
      (∀ s ∈ gens (fun q => αq F G hG q) (αinf F G hG) (p :: l), ∀ x ∈ E, s x ∈ E) →
      IrredUnder E (gens (fun q => αq F G hG q) (αinf F G hG) (p :: l)) →
      ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
        (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'), IsAdmissible ρ' ∧
          ρ'.IsIrreducible ∧
        ∃ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 ∧
          (∀ x, j x ∈ E) ∧ ∀ y x, j (ρ' y x) = αq F G hG p y (j x))
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1)
    (E₀ : Finset (Langlands.Global.FinitePlace F)) (hE₀ : E₀ ⊆ Ebad)
    (x₀ : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hx₀P : x₀ ∈ P) (hx₀ : x₀ ≠ 0)
    (hx₀fix : x₀ ∈ tailFixed F G hG U E₀)
    (hHecke : ∀ p ∉ Ebad, ∀ y₀ : PlaceGroupPoints F G (.inr p), ∃ c : ℂ,
      ∀ x ∈ P, (∀ u ∈ U p, αq F G hG p u x = x) →
        ∫ y, (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) (hU p) (μp p) y₀) y •
          αq F G hG p y x ∂(μp p) = c • x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (restrictedTest F G U finf fs S)
          (Measure.haar : Measure (AdelicGroupPoints F G))),
        IsTraceClass (P.orthogonalProjectionOnto ∘L
          canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L P.subtypeL) →
        operatorTrace (P.orthogonalProjectionOnto ∘L
          canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L P.subtypeL) =
          (κ : ℂ) * operatorTrace (Winf.orthogonalProjectionOnto ∘L
            Analysis.integratedIsometricAction μinf (αinf F G hG) (fun _ y => norm_Rb F G hG _ y)
              (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf ∘L
            Winf.subtypeL) *
          ∏ q ∈ S, Character.distribution (μp q) (ρq q) (hρq q) (fs q) := by
  classical
  obtain ⟨κ, hκ, hsplit⟩ := exists_restrictedTest_split U hG hU hUint hii μp μinf Ebad hμU
  refine ⟨κ, hκ, fun S hS finf hfinf fs hf htc => ?_⟩
  -- the operators
  let Xi := Analysis.integratedIsometricAction μinf (αinf F G hG) (fun _ y => norm_Rb F G hG _ y)
    (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf
  let Xq : Langlands.Global.FinitePlace F → (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
      →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) := fun q =>
    RestrictedTensor.heckeOperator (μp q) (Rb F G hG) (ofPlace F G (.inr q)) (norm_Rb F G hG)
      (continuous_αq F G hG q) (fs q)
  have hXq : ∀ q x, Xq q x = ∫ y, fs q y • αq F G hG q y x ∂μp q := fun q x => rfl
  have hXqdef : ∀ q, Xq q = Analysis.integratedIsometricAction (μp q) (αq F G hG q)
      (fun g y => norm_Rb F G hG _ y) (fun y => (continuous_αq F G hG q y).aestronglyMeasurable)
      (fs q) ((fs q).integrable (μp q)) := fun q => rfl
  let Rf := canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf
  have hRf : Rf = (S.toList.map Xq).prod ∘L
      (Xi ∘L ((κ : ℂ) • (tailFixed F G hG U S).starProjection)) :=
    hsplit S hS finf hfinf fs hf
  -- the subspaces
  let FS := tailFixed F G hG U S
  let ES := P ⊓ FS
  have hPc : IsClosed (P : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) := hP.1
  have hESc : IsClosed (ES : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
    hPc.inter (RestrictedTensor.isClosed_fixedSubspace _)
  have : CompleteSpace ES := hESc.completeSpace_coe
  have hPinv : ∀ g, ∀ x ∈ P, Rb F G hG g x ∈ P := hP.2.2.1
  -- invariance of `P` and `FS`
  have hXiP : ∀ x ∈ P, Xi x ∈ P :=
    integratedIsometricAction_mapsTo μinf (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) _ _
      finf hfinf P (fun g x hx => hPinv _ x hx)
  have hXiF : ∀ x ∈ FS, Xi x ∈ FS :=
    integratedIsometricAction_mapsTo μinf (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) _ _
      finf hfinf FS (fun g => tailFixed_invariant_inf F G hG U S g)
  have hXqP : ∀ q, ∀ x ∈ P, Xq q x ∈ P := fun q => by
    rw [hXqdef]
    exact integratedIsometricAction_mapsTo (μp q) (αq F G hG q)
      (fun g x y => inner_Rb F G hG _ x y) _ _ (fs q) _ P (fun g x hx => hPinv _ x hx)
  have hXqF : ∀ q ∈ S.toList, ∀ x ∈ FS, Xq q x ∈ FS := fun q hq => by
    rw [hXqdef]
    exact integratedIsometricAction_mapsTo (μp q) (αq F G hG q)
      (fun g x y => inner_Rb F G hG _ x y) _ _ (fs q) _ FS
      (fun g => tailFixed_invariant_place F G hG U S (Finset.mem_toList.mp hq) g)
  have hprodP : ∀ x ∈ P, (S.toList.map Xq).prod x ∈ P :=
    list_prod_mapsTo P (S.toList.map Xq) fun T hT => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
      exact hXqP q
  have hprodF : ∀ x ∈ FS, (S.toList.map Xq).prod x ∈ FS :=
    list_prod_mapsTo FS (S.toList.map Xq) fun T hT => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact hXqF q hq
  -- `R(f)` maps `P` into `E_S`
  have hY : ∀ x ∈ P, Rf x ∈ ES := by
    intro x hx
    rw [hRf]
    change (S.toList.map Xq).prod (Xi ((κ : ℂ) • FS.starProjection x)) ∈ ES
    exact ⟨hprodP _ (hXiP _ (P.smul_mem _
        (starProjection_tailFixed_mem F G hG U S P hPinv x hx))),
      hprodF _ (hXiF _ (FS.smul_mem _ (FS.starProjection_apply_mem x)))⟩
  obtain ⟨htcE, htrE⟩ := trace_compression_of_mapsTo P ES inf_le_left Rf hY htc
  -- `X_∞` commutes with the local operators
  have hXiXq : ∀ q, Commute Xi (Xq q) := fun q => by
    rw [hXqdef]
    exact Analysis.commute_integratedIsometricAction (μp q) (αq F G hG q) _ _ (fs q) _ Xi
      fun y => (Analysis.commute_integratedIsometricAction μinf (αinf F G hG) _ _ finf hfinf
        (αq F G hG q y) fun g => commute_αq_αinf F G hG q y g).symm
  have hXiprod : Commute Xi (S.toList.map Xq).prod :=
    Commute.list_prod_right _ _ fun T hT => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
      exact hXiXq q
  -- on `E_S`, `R(f)` is `κ · X_∞ ∘ ∏ X_q`
  have hcompress : ES.orthogonalProjectionOnto ∘L Rf ∘L ES.subtypeL =
      (κ : ℂ) • (ES.orthogonalProjectionOnto ∘L (Xi ∘L (S.toList.map Xq).prod) ∘L
        ES.subtypeL) := by
    refine ContinuousLinearMap.ext fun y => ?_
    have hyF : (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ FS := y.2.2
    have hproj : FS.starProjection (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) =
        y := Submodule.starProjection_eq_self_iff.mpr hyF
    have hcomm : (S.toList.map Xq).prod
        (Xi (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) =
        Xi ((S.toList.map Xq).prod y) :=
      (congrArg (fun T : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) => T y) hXiprod.eq).symm
    change ES.orthogonalProjectionOnto (Rf y) =
      (κ : ℂ) • ES.orthogonalProjectionOnto (Xi ((S.toList.map Xq).prod y))
    rw [hRf]
    change ES.orthogonalProjectionOnto ((S.toList.map Xq).prod
      (Xi ((κ : ℂ) • FS.starProjection y))) = _
    rw [hproj, map_smul, map_smul, map_smul, hcomm]
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [hcompress] at htcE htrE
  have htcX : IsTraceClass (ES.orthogonalProjectionOnto ∘L (Xi ∘L (S.toList.map Xq).prod) ∘L
      ES.subtypeL) := by
    have := isTraceClass_smul (κ : ℂ)⁻¹ _ htcE
    rwa [inv_smul_smul₀ hκ0] at this
  -- the irreducibility of `E_S` and the trace induction
  have hES0 : ES ≠ ⊥ := by
    intro h
    have hx : x₀ ∈ ES := ⟨hx₀P, mem_tailFixed.mpr fun k hk =>
      mem_tailFixed.mp hx₀fix k (RestrictedTensor.compactTail_anti U (hE₀.trans hS) hk)⟩
    rw [h] at hx
    exact hx₀ ((Submodule.mem_bot ℂ).mp hx)
  have hESinv : ∀ s ∈ gens (fun q => αq F G hG q) (αinf F G hG) S.toList, ∀ x ∈ ES, s x ∈ ES := by
    rintro s (⟨g, rfl⟩ | ⟨q, hq, y, rfl⟩) x ⟨hxP, hxF⟩
    · exact ⟨hPinv _ x hxP, tailFixed_invariant_inf F G hG U S g x hxF⟩
    · exact ⟨hPinv _ x hxP,
        tailFixed_invariant_place F G hG U S (Finset.mem_toList.mp hq) y x hxF⟩
  have hESirr : IrredUnder ES (gens (fun q => αq F G hG q) (αinf F G hG) S.toList) :=
    spherical_irreducible F G hG U P hP hU hii μp S (fun p hp => hHecke p fun h => hp (hS h))
      S.toList fun q => Finset.mem_toList
  have hind := trace_compression_list μp (fun q => αq F G hG q)
    (fun q g x y => inner_Rb F G hG _ x y) (fun q x => continuous_αq F G hG q x) μinf
    (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) (fun x => continuous_αinf F G hG x)
    (fun q y g => commute_αq_αinf F G hG q y g)
    (fun q q' h y y' => commute_αq_αq F G hG h y y') P Winf hWinf hisoinf ρq hρq hisoq hocc
    (fun g y => norm_Rb F G hG _ y) (fun y => (continuous_αinf F G hG y).aestronglyMeasurable)
    finf hfinf fs Xq hXq S.toList S.nodup_toList ES hES0 inf_le_left hESinv hESirr htcX
  rw [htrE, operatorTrace_smul _ _ htcX, hind, Finset.prod_map_toList, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The trace of the restricted product operator on an irreducible summand.** Let `P` be an
irreducible summand with a closed `G(F_∞)`-invariant `Winf` satisfying the isotypy hypothesis
`hisoinf`, local factors `ρq` with the isotypy hypothesis `hisoq`, and the occurrence
hypothesis `hocc`. Let `μp p (U p) = 1` for `p ∉ Ebad`, let `x₀ ∈ P` be nonzero and fixed by
`compactTail U E₀` with `E₀ ⊆ Ebad`, and let the double coset operators at the places `p ∉ Ebad`
act by scalars on the `U p`-fixed vectors of `P` (`hHecke`). Then there is `κ > 0` with the box
identity `Measure.haar {g | g_∞ ∈ C, g_v ∈ U v for all v} = μinf C · ∏_{p ∈ Ebad} μp p (U p) · κ`
for every set `C ⊆ G(F_∞)`, such that for every finite set `S ⊇ Ebad`, every `μinf`-integrable
`finf` and all Schwartz–Bruhat `fs` with
`f = restrictedTest U finf fs S` integrable and the compression of `R(f)` to `P` trace class,
`operatorTrace (R(f) on P) = κ · operatorTrace (R_∞(finf) on Winf) · ∏_{q ∈ S} Θ_{ρq q}(fs q)`,
for the Library's chosen-basis `operatorTrace` (the compression of `R_∞(finf)` to `Winf` is not
assumed trace class). -/
theorem exists_trace_restrictedTest_box (hG : IsConnectedReductive G)
    [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (Winf : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [CompleteSpace Winf] (hWinf : ∀ g, ∀ x ∈ Winf, αinf F G hG g x ∈ Winf)
    (hisoinf : ∀ (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
      [CompleteSpace E] (hE : ∀ g, ∀ x ∈ E, αinf F G hG g x ∈ E),
      E ≠ ⊥ → E ≤ P → IrredUnder E (Set.range (αinf F G hG)) →
      ∃ U : E ≃ₗᵢ[ℂ] Winf, ∀ g x, U (restrictAction (αinf F G hG) E hE g x) =
        restrictAction (αinf F G hG) Winf hWinf g (U x))
    {V : Langlands.Global.FinitePlace F → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    (ρq : ∀ q, Representation ℂ (PlaceGroupPoints F G (.inr q)) (V q))
    (hρq : ∀ q, IsAdmissible (ρq q))
    (hisoq : ∀ q (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr q)) V'), IsSmooth ρ' → ρ'.IsIrreducible →
      ∀ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
        LinearMap.range j ≤ P → (∀ y x, j (ρ' y x) = αq F G hG q y (j x)) →
        ∃ e : V' ≃ₗ[ℂ] V q, ∀ y x, e (ρ' y x) = ρq q y (e x))
    (hocc : ∀ (p : Langlands.Global.FinitePlace F) (l : List (Langlands.Global.FinitePlace F)),
      p ∉ l → ∀ (E : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
        [CompleteSpace E], E ≠ ⊥ → E ≤ P →
      (∀ s ∈ gens (fun q => αq F G hG q) (αinf F G hG) (p :: l), ∀ x ∈ E, s x ∈ E) →
      IrredUnder E (gens (fun q => αq F G hG q) (αinf F G hG) (p :: l)) →
      ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
        (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'), IsAdmissible ρ' ∧
          ρ'.IsIrreducible ∧
        ∃ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 ∧
          (∀ x, j x ∈ E) ∧ ∀ y x, j (ρ' y x) = αq F G hG p y (j x))
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1)
    (E₀ : Finset (Langlands.Global.FinitePlace F)) (hE₀ : E₀ ⊆ Ebad)
    (x₀ : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hx₀P : x₀ ∈ P) (hx₀ : x₀ ≠ 0)
    (hx₀fix : x₀ ∈ tailFixed F G hG U E₀)
    (hHecke : ∀ p ∉ Ebad, ∀ y₀ : PlaceGroupPoints F G (.inr p), ∃ c : ℂ,
      ∀ x ∈ P, (∀ u ∈ U p, αq F G hG p u x = x) →
        ∫ y, (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) (hU p) (μp p) y₀) y •
          αq F G hG p y x ∂(μp p) = c • x) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ C : Set (InfiniteAdelicGroupPoints F G),
        (Measure.haar : Measure (AdelicGroupPoints F G))
            {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
          μinf C * (∏ p ∈ Ebad, μp p (U p)) * ENNReal.ofReal κ) ∧
      ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (restrictedTest F G U finf fs S)
          (Measure.haar : Measure (AdelicGroupPoints F G))),
        IsTraceClass (P.orthogonalProjectionOnto ∘L
          canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L P.subtypeL) →
        operatorTrace (P.orthogonalProjectionOnto ∘L
          canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L P.subtypeL) =
          (κ : ℂ) * operatorTrace (Winf.orthogonalProjectionOnto ∘L
            Analysis.integratedIsometricAction μinf (αinf F G hG) (fun _ y => norm_Rb F G hG _ y)
              (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf ∘L
            Winf.subtypeL) *
          ∏ q ∈ S, Character.distribution (μp q) (ρq q) (hρq q) (fs q) := by
  classical
  obtain ⟨κ, hκ, hbox, hsplit⟩ := exists_restrictedTest_split_box U hG hU hUint hii μp μinf Ebad hμU
  refine ⟨κ, hκ, hbox, fun S hS finf hfinf fs hf htc => ?_⟩
  -- the operators
  let Xi := Analysis.integratedIsometricAction μinf (αinf F G hG) (fun _ y => norm_Rb F G hG _ y)
    (fun y => (continuous_αinf F G hG y).aestronglyMeasurable) finf hfinf
  let Xq : Langlands.Global.FinitePlace F → (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
      →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) := fun q =>
    RestrictedTensor.heckeOperator (μp q) (Rb F G hG) (ofPlace F G (.inr q)) (norm_Rb F G hG)
      (continuous_αq F G hG q) (fs q)
  have hXq : ∀ q x, Xq q x = ∫ y, fs q y • αq F G hG q y x ∂μp q := fun q x => rfl
  have hXqdef : ∀ q, Xq q = Analysis.integratedIsometricAction (μp q) (αq F G hG q)
      (fun g y => norm_Rb F G hG _ y) (fun y => (continuous_αq F G hG q y).aestronglyMeasurable)
      (fs q) ((fs q).integrable (μp q)) := fun q => rfl
  let Rf := canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf
  have hRf : Rf = (S.toList.map Xq).prod ∘L
      (Xi ∘L ((κ : ℂ) • (tailFixed F G hG U S).starProjection)) :=
    hsplit S hS finf hfinf fs hf
  -- the subspaces
  let FS := tailFixed F G hG U S
  let ES := P ⊓ FS
  have hPc : IsClosed (P : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) := hP.1
  have hESc : IsClosed (ES : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
    hPc.inter (RestrictedTensor.isClosed_fixedSubspace _)
  have : CompleteSpace ES := hESc.completeSpace_coe
  have hPinv : ∀ g, ∀ x ∈ P, Rb F G hG g x ∈ P := hP.2.2.1
  -- invariance of `P` and `FS`
  have hXiP : ∀ x ∈ P, Xi x ∈ P :=
    integratedIsometricAction_mapsTo μinf (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) _ _
      finf hfinf P (fun g x hx => hPinv _ x hx)
  have hXiF : ∀ x ∈ FS, Xi x ∈ FS :=
    integratedIsometricAction_mapsTo μinf (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) _ _
      finf hfinf FS (fun g => tailFixed_invariant_inf F G hG U S g)
  have hXqP : ∀ q, ∀ x ∈ P, Xq q x ∈ P := fun q => by
    rw [hXqdef]
    exact integratedIsometricAction_mapsTo (μp q) (αq F G hG q)
      (fun g x y => inner_Rb F G hG _ x y) _ _ (fs q) _ P (fun g x hx => hPinv _ x hx)
  have hXqF : ∀ q ∈ S.toList, ∀ x ∈ FS, Xq q x ∈ FS := fun q hq => by
    rw [hXqdef]
    exact integratedIsometricAction_mapsTo (μp q) (αq F G hG q)
      (fun g x y => inner_Rb F G hG _ x y) _ _ (fs q) _ FS
      (fun g => tailFixed_invariant_place F G hG U S (Finset.mem_toList.mp hq) g)
  have hprodP : ∀ x ∈ P, (S.toList.map Xq).prod x ∈ P :=
    list_prod_mapsTo P (S.toList.map Xq) fun T hT => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
      exact hXqP q
  have hprodF : ∀ x ∈ FS, (S.toList.map Xq).prod x ∈ FS :=
    list_prod_mapsTo FS (S.toList.map Xq) fun T hT => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact hXqF q hq
  -- `R(f)` maps `P` into `E_S`
  have hY : ∀ x ∈ P, Rf x ∈ ES := by
    intro x hx
    rw [hRf]
    change (S.toList.map Xq).prod (Xi ((κ : ℂ) • FS.starProjection x)) ∈ ES
    exact ⟨hprodP _ (hXiP _ (P.smul_mem _
        (starProjection_tailFixed_mem F G hG U S P hPinv x hx))),
      hprodF _ (hXiF _ (FS.smul_mem _ (FS.starProjection_apply_mem x)))⟩
  obtain ⟨htcE, htrE⟩ := trace_compression_of_mapsTo P ES inf_le_left Rf hY htc
  -- `X_∞` commutes with the local operators
  have hXiXq : ∀ q, Commute Xi (Xq q) := fun q => by
    rw [hXqdef]
    exact Analysis.commute_integratedIsometricAction (μp q) (αq F G hG q) _ _ (fs q) _ Xi
      fun y => (Analysis.commute_integratedIsometricAction μinf (αinf F G hG) _ _ finf hfinf
        (αq F G hG q y) fun g => commute_αq_αinf F G hG q y g).symm
  have hXiprod : Commute Xi (S.toList.map Xq).prod :=
    Commute.list_prod_right _ _ fun T hT => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
      exact hXiXq q
  -- on `E_S`, `R(f)` is `κ · X_∞ ∘ ∏ X_q`
  have hcompress : ES.orthogonalProjectionOnto ∘L Rf ∘L ES.subtypeL =
      (κ : ℂ) • (ES.orthogonalProjectionOnto ∘L (Xi ∘L (S.toList.map Xq).prod) ∘L
        ES.subtypeL) := by
    refine ContinuousLinearMap.ext fun y => ?_
    have hyF : (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ FS := y.2.2
    have hproj : FS.starProjection (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) =
        y := Submodule.starProjection_eq_self_iff.mpr hyF
    have hcomm : (S.toList.map Xq).prod
        (Xi (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) =
        Xi ((S.toList.map Xq).prod y) :=
      (congrArg (fun T : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) => T y) hXiprod.eq).symm
    change ES.orthogonalProjectionOnto (Rf y) =
      (κ : ℂ) • ES.orthogonalProjectionOnto (Xi ((S.toList.map Xq).prod y))
    rw [hRf]
    change ES.orthogonalProjectionOnto ((S.toList.map Xq).prod
      (Xi ((κ : ℂ) • FS.starProjection y))) = _
    rw [hproj, map_smul, map_smul, map_smul, hcomm]
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [hcompress] at htcE htrE
  have htcX : IsTraceClass (ES.orthogonalProjectionOnto ∘L (Xi ∘L (S.toList.map Xq).prod) ∘L
      ES.subtypeL) := by
    have := isTraceClass_smul (κ : ℂ)⁻¹ _ htcE
    rwa [inv_smul_smul₀ hκ0] at this
  -- the irreducibility of `E_S` and the trace induction
  have hES0 : ES ≠ ⊥ := by
    intro h
    have hx : x₀ ∈ ES := ⟨hx₀P, mem_tailFixed.mpr fun k hk =>
      mem_tailFixed.mp hx₀fix k (RestrictedTensor.compactTail_anti U (hE₀.trans hS) hk)⟩
    rw [h] at hx
    exact hx₀ ((Submodule.mem_bot ℂ).mp hx)
  have hESinv : ∀ s ∈ gens (fun q => αq F G hG q) (αinf F G hG) S.toList, ∀ x ∈ ES, s x ∈ ES := by
    rintro s (⟨g, rfl⟩ | ⟨q, hq, y, rfl⟩) x ⟨hxP, hxF⟩
    · exact ⟨hPinv _ x hxP, tailFixed_invariant_inf F G hG U S g x hxF⟩
    · exact ⟨hPinv _ x hxP,
        tailFixed_invariant_place F G hG U S (Finset.mem_toList.mp hq) y x hxF⟩
  have hESirr : IrredUnder ES (gens (fun q => αq F G hG q) (αinf F G hG) S.toList) :=
    spherical_irreducible F G hG U P hP hU hii μp S (fun p hp => hHecke p fun h => hp (hS h))
      S.toList fun q => Finset.mem_toList
  have hind := trace_compression_list μp (fun q => αq F G hG q)
    (fun q g x y => inner_Rb F G hG _ x y) (fun q x => continuous_αq F G hG q x) μinf
    (αinf F G hG) (fun g x y => inner_Rb F G hG _ x y) (fun x => continuous_αinf F G hG x)
    (fun q y g => commute_αq_αinf F G hG q y g)
    (fun q q' h y y' => commute_αq_αq F G hG h y y') P Winf hWinf hisoinf ρq hρq hisoq hocc
    (fun g y => norm_Rb F G hG _ y) (fun y => (continuous_αinf F G hG y).aestronglyMeasurable)
    finf hfinf fs Xq hXq S.toList S.nodup_toList ES hES0 inf_le_left hESinv hESirr htcX
  rw [htrE, operatorTrace_smul _ _ htcX, hind, Finset.prod_map_toList, mul_assoc]

end Adelic

end Langlands.TraceFormula.L2Factorization
