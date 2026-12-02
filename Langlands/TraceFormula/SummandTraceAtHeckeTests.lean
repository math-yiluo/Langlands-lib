import Langlands.TraceFormula.ExactFactorizationAnyPlaces

/-!
# The trace of a summand at Hecke test functions

Let `P` be an irreducible summand of `L²([G])` whose trace factorizes exactly
(`operatorTrace_compression_of_factorization`), and let `T₀ ⊆ S` be finite sets of finite places
such that the integral subgroups `U_p` have volume one for `p ∉ T₀`. Take a restricted tensor
product `f = f_∞ ⊗ ⊗_{p ∈ S} f_p ⊗ ⊗_{p ∉ S} 1_{U_p}` whose factors at the places `p ∈ S \ T₀`
are elements `h_p` of the Hecke algebras of the `U_p`. This module evaluates the trace of the
compression of `R(f)` to `P` in the two cases that occur for `GL_n`:

* if the `U_p`-fixed vectors of the local component `ρ_p` form a line for every `p ∉ T₀`, with
  the Hecke algebra acting by the character `χ_p`, the trace is
  `c · tr σ(f_∞) · ∏_{p ∈ T₀} Θ_p(f_p) · ∏_{p ∈ S \ T₀} χ_p(h_p)`;
* if `ρ_p` has no nonzero `U_p`-fixed vector at some exceptional place `p ∉ T₀`, the trace is
  zero.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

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
/-- **The trace of a summand with spherical lines at Hecke tests.** If the `U_p`-fixed vectors of
`ρ_p` form a line for every `p ∉ T₀`, on which the Hecke algebra of `U_p` acts by `χ_p`, and
`vol(U_p) = 1` for `p ∉ T₀`, then for `T₀ ⊆ S` and a restricted tensor product `f` whose factors at
`p ∈ S \ T₀` are Hecke elements `h_p`, the trace of the compression of `R(f)` to `P` is
`c · tr σ(f_∞) · ∏_{p ∈ T₀} Θ_p(f_p) · ∏_{p ∈ S \ T₀} χ_p(h_p)`. -/
theorem operatorTrace_compression_heckeTests_of_fixedLines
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
    (T₀ S : Finset (Langlands.Global.FinitePlace F)) (hTS : T₀ ⊆ S)
    (hvol : ∀ p ∉ T₀, (μp p).real (U p : Set (PlaceGroupPoints F G (.inr p))) = 1)
    (hline : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1)
    (χ : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) → ℂ)
    (hχ : ∀ p ∉ T₀, ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
      (x : fixedVectors (ρ p) (U p).toSubgroup),
      Hecke.cornerAction (μp p) (ρ p) (hρ p).1 (U p) (hU p) h x = χ p h • x)
    (h : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf))
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hfs : ∀ p ∈ S, p ∉ T₀ → fs p = Character.cornerTestFunction (μp p) (U p) (hU p) (h p))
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
        (∏ p ∈ T₀, Character.distribution (μp p) (ρ p) (hρ p) (fs p)) *
        ∏ p ∈ S \ T₀, χ p (h p) := by
  rw [operatorTrace_compression_of_factorization hG U hU μp μinf P ρ hρ σ hσnorm hσmeas Ebad c
    hform S finf hfinf hσf fs f hfdef hf hRP]
  have hone : ∏ p ∈ Ebad \ S, ((μp p).real (U p : Set (PlaceGroupPoints F G (.inr p))) : ℂ) *
      (Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) : ℂ) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have hpT : p ∉ T₀ := fun hT => (Finset.mem_sdiff.mp hp).2 (hTS hT)
    rw [hvol p hpT, hline p hpT]
    norm_num
  have hsplit : ∏ p ∈ S, Character.distribution (μp p) (ρ p) (hρ p) (fs p) =
      (∏ p ∈ T₀, Character.distribution (μp p) (ρ p) (hρ p) (fs p)) *
        ∏ p ∈ S \ T₀, χ p (h p) := by
    rw [← Finset.prod_sdiff hTS, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpT : p ∉ T₀ := (Finset.mem_sdiff.mp hp).2
    rw [hfs p hpS hpT]
    exact Character.distribution_cornerTestFunction_of_finrank_eq_one (μp p) (ρ p) (hρ p) (U p)
      (hU p) (hline p hpT) (χ p) (hχ p hpT) (h p)
  rw [hone, mul_one, hsplit, ← mul_assoc]

omit [μinf.IsHaarMeasure] in
include hU in
open Classical in
/-- **The trace of a summand without spherical vectors at Hecke tests.** If `ρ_{p₀}` has no nonzero
`U_{p₀}`-fixed vector at a place `p₀ ∈ Ebad` with `p₀ ∉ T₀`, then for an arbitrary finite set `S`
of places and a restricted tensor product `f` whose factors at `p ∈ S \ T₀` are Hecke elements
`h_p`, the trace of the compression of `R(f)` to `P` is zero. -/
theorem operatorTrace_compression_heckeTests_of_finrank_eq_zero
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
    (T₀ S : Finset (Langlands.Global.FinitePlace F))
    (p₀ : Langlands.Global.FinitePlace F) (hp₀T : p₀ ∉ T₀) (hp₀E : p₀ ∈ Ebad)
    (hzero : Module.finrank ℂ (fixedVectors (ρ p₀) (U p₀).toSubgroup) = 0)
    (h : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf))
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hfs : ∀ p ∈ S, p ∉ T₀ → fs p = Character.cornerTestFunction (μp p) (U p) (hU p) (h p))
    (f : AdelicGroupPoints F G → ℂ)
    (hfdef : ∀ x, f x =
      {y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}.indicator
        (fun y => finf (infinite F G y) * ∏ p ∈ S, fs p (atPlace F G (.inr p) y)) x)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hRP : IsTraceClass (E := (P : Submodule ℂ _))
      (P.orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L P.subtypeL)) :
    operatorTrace (E := (P : Submodule ℂ _))
        (P.orthogonalProjectionOnto ∘L canonicalIntegratedAction F G hG f hf ∘L P.subtypeL) =
      0 := by
  rw [operatorTrace_compression_of_factorization hG U hU μp μinf P ρ hρ σ hσnorm hσmeas Ebad c
    hform S finf hfinf hσf fs f hfdef hf hRP]
  by_cases hp₀S : p₀ ∈ S
  · have hz : ∏ p ∈ S, Character.distribution (μp p) (ρ p) (hρ p) (fs p) = 0 := by
      refine Finset.prod_eq_zero hp₀S ?_
      rw [hfs p₀ hp₀S hp₀T]
      exact Character.distribution_cornerTestFunction_of_finrank_eq_zero (μp p₀) (ρ p₀) (hρ p₀)
        (U p₀) (hU p₀) hzero (h p₀)
    rw [hz, mul_zero, zero_mul]
  · have hz : ∏ p ∈ Ebad \ S, ((μp p).real (U p : Set (PlaceGroupPoints F G (.inr p))) : ℂ) *
        (Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) : ℂ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hp₀E, hp₀S⟩) ?_
      rw [hzero]
      norm_num
    rw [hz, mul_zero]

end Langlands.TraceFormula
