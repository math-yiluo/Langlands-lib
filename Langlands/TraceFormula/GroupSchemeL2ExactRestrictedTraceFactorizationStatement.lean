import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement

/-!
# Restricted tensor product trace factorization with the exact Haar constant

`GroupSchemeL2ExactRestrictedTraceFactorizationStatement` strengthens
`GroupSchemeL2RestrictedTraceFactorizationStatement` by determining the positive constant `c`
in the trace formula `tr (P R(f) P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)`. The constant is
the one forced by the Haar measures alone, the same for every irreducible summand `P`: for every
measurable `W ⊆ G(F_∞)` of finite positive `μinf`-measure, the `Measure.haar`-volume of the set
of adelic points with archimedean component in `W` and all finite components in the `U v` is
`c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`. Outside `Ebad` the Haar measures give `U p` mass one.

The module contains no proof; the paired Markdown gives the sources and the argument.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

/-- **Restricted tensor product trace factorization on an irreducible summand of `L²([G])`,
with the exact constant.** The hypotheses and the data are those of
`GroupSchemeL2RestrictedTraceFactorizationStatement`: compact open subgroups `U v` forming an
integral family, Haar measures `μp v` with `μp v (U v) = 1` for almost all `v`, a Haar measure
`μinf` on `G(F_∞)`, and an irreducible closed invariant subspace `P` of `L²([G])`, which give
local components `ρ p` and `σ`, a finite set `Ebad` and unramified Hecke characters.

In addition, `μp p (U p) = 1` for every `p ∉ Ebad`, and the constant `c > 0` of the trace formula
is determined by the measures: for every measurable `W ⊆ G(F_∞)` with `0 < μinf W < ∞`,
`Measure.haar {y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p} = c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`.
Equivalently, if `Measure.haar` is the image of `μinf × ∏_{p ∈ S} μp p × ν` for `S ⊇ Ebad` and a
Haar measure `ν` on the points with trivial components at `∞` and at `S`, then `c` is the
`ν`-volume of the product of the `U p`, `p ∉ S`. Then for every finite `S ⊇ Ebad`, the trace on
`P` of `R(f)` for `f(g) = f_∞(g_∞) ∏_{p ∈ S} f_p(g_p) ∏_{p ∉ S} 1_{U p}(g_p)` is
`c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)` whenever `f` is integrable and the compression of `R(f)`
to `P` and `σ(f_∞)` are trace class. -/
def GroupSchemeL2ExactRestrictedTraceFactorizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))),
    IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup) →
    (∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v) →
    ∀ (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
      [∀ v, (μp v).IsHaarMeasure],
    (∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, μp v (U v) = 1) →
    ∀ (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure],
    let R := RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
    let Rloc : ∀ v : Langlands.Global.FinitePlace F,
        Representation ℂ (PlaceGroupPoints F G (.inr v))
          (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
      fun v => R.comp (ofPlace F G (.inr v))
    ∀ (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
      [CompleteSpace P], Langlands.Analysis.IsIrreducibleSubrepresentation R P →
      ∃ (V : Langlands.Global.FinitePlace F → Type) (_ : ∀ p, AddCommGroup (V p))
        (_ : ∀ p, Module ℂ (V p))
        (ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p))
        (hρ : ∀ p, IsAdmissible (ρ p))
        (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H)
        (σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
        (hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖)
        (hσmeas : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μinf)
        (Ebad : Finset (Langlands.Global.FinitePlace F)),
        (∀ p, (ρ p).IsIrreducible) ∧
        (∀ p, ∃ j₀ : V p →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
          j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧ ∀ y x, j₀ (ρ p y x) = Rloc p y (j₀ x)) ∧
        (∀ (p : Langlands.Global.FinitePlace F) (V' : Type) [AddCommGroup V'] [Module ℂ V']
            (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'),
          IsSmooth ρ' → ρ'.IsIrreducible →
          ∀ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
            LinearMap.range j ≤ P → (∀ y x, j (ρ' y x) = Rloc p y (j x)) →
            ∃ E : V' ≃ₗ[ℂ] V p, ∀ y x, E (ρ' y x) = ρ p y (E x)) ∧
        Langlands.Archimedean.IsContinuousRepresentation σ ∧
        Langlands.Archimedean.IsTopologicallyIrreducible σ ∧
        (∃ jinf : H →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
          (∀ x, jinf x ∈ P) ∧ ∀ g x, jinf (σ g x) = R (ofInfinite F G g) (jinf x)) ∧
        (∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
            (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H')),
          Langlands.Archimedean.IsContinuousRepresentation σ' →
          (∀ g x, ‖σ' g x‖ = ‖x‖) →
          Langlands.Archimedean.IsTopologicallyIrreducible σ' →
          ∀ j : H' →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
            (∀ x, j x ∈ P) → (∀ g x, j (σ' g x) = R (ofInfinite F G g) (j x)) →
            ∃ E : H' ≃ₗᵢ[ℂ] H, ∀ g x, E (σ' g x) = σ g (E x)) ∧
        (∀ p ∉ Ebad,
          (∃ x : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup,
            ((x : smoothVectors (Rloc p)) :
              Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P ∧ x ≠ 0) ∧
          Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1) ∧
        (∀ p, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1 →
          ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
                (x : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup),
              ((x : smoothVectors (Rloc p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P →
              Hecke.cornerAction (μp p) (smoothPart (Rloc p)) (isSmooth_smoothPart (Rloc p))
                (U p) (hU p) h x = χ h • x) ∧
            (∀ h, ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(μp p)) ∧
            (∀ h, χ (star h) = starRingEnd ℂ (χ h)) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (ρ p) (U p).toSubgroup),
              Hecke.cornerAction (μp p) (ρ p) (hρ p).1 (U p) (hU p) h x = χ h • x) ∧
        ∃ c : ℝ, 0 < c ∧
          (∀ p ∉ Ebad, μp p (U p) = 1) ∧
          (∀ W : Set (InfiniteAdelicGroupPoints F G), MeasurableSet W → μinf W ≠ 0 →
            μinf W ≠ ⊤ →
            (Measure.haar : Measure (AdelicGroupPoints F G))
                {y | infinite F G y ∈ W ∧ ∀ p, atPlace F G (.inr p) y ∈ U p} =
              ENNReal.ofReal c * μinf W * ∏ p ∈ Ebad, μp p (U p)) ∧
          ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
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
                      ∏ p ∈ S, Character.distribution (μp p) (ρ p) (hρ p) (fs p)

end Langlands.TraceFormula
