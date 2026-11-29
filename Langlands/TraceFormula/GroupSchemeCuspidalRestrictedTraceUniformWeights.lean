import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationStatement
import Langlands.BaseChange.UnitTwistedTrace
import Langlands.TraceFormula.RestrictedTraceSphericalPadding

/-!
# Uniform local weights of the traces on an irreducible cuspidal summand

`GroupSchemeCuspidalRestrictedTraceFactorizationStatement` factors the trace and the twisted
trace on an irreducible cuspidal summand for test functions whose finite set of non-unit
places contains an exceptional set depending on the summand. This module derives from it a
form valid for every finite set of places containing a fixed finite set `B`: at the places
outside `B` the local trace of the test enters through its ratio `x p` to the trace of the
unit, and the unit traces at the exceptional places outside `B` enter the coefficient.

`RestrictedPadding.restrictedTrace_pad_scalars` is the finite-product argument for an
abstract restricted trace factorization.
`GroupSchemeCuspidalRestrictedTraceUniformWeightsStatement` is the resulting statement for a
cuspidal summand, with the factorization statement as its hypothesis, and
`groupSchemeCuspidalRestrictedTraceUniformWeights` proves it.
-/

noncomputable section

universe u uκ uA uX uT

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj BigOperators
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange

namespace Langlands.TraceFormula

namespace RestrictedPadding

/-- A trace formula valid for the finite sets of places containing an exceptional set,
with unit traces equal to one outside that set, extends to every finite set of places
containing a fixed finite set `B`: at the places outside `B` where the local trace of
the test is a scalar `x p` times the unit trace, the scalar replaces the local trace,
and the unit traces at the exceptional places outside `B` enter the coefficient. -/
theorem restrictedTrace_pad_scalars {κ : Type uκ} [DecidableEq κ] {A : Type uA}
    {X : κ → Type uX} {T : κ → Type uT} (coord : ∀ p, A → X p) (U : ∀ p, Set (X p))
    (ev : ∀ p, T p → X p → ℂ) (w : A → ℂ) (dflt : ∀ p, T p)
    (hunit : ∀ p x, ev p (dflt p) x = Set.indicator (U p) (fun _ => (1 : ℂ)) x)
    (Q : (A → ℂ) → ℂ → Prop) (D : ∀ p, T p → ℂ) (Ebad : Finset κ) (c : ℂ)
    (hQ : ∀ places : Finset κ, Ebad ⊆ places → ∀ fs : ∀ p : places, T p.1,
      Q (restrictedTest coord U ev w places fs) (c * ∏ p : places, D p.1 (fs p)))
    (hm1 : ∀ p, p ∉ Ebad → D p (dflt p) = 1)
    (B places : Finset κ) (hB : B ⊆ places) (fs : ∀ p : places, T p.1) (x : κ → ℂ)
    (hx : ∀ p : places, p.1 ∉ B → D p.1 (fs p) = x p.1 * D p.1 (dflt p.1)) :
    Q (restrictedTest coord U ev w places fs)
      (c * (∏ p ∈ Ebad \ B, D p (dflt p)) *
        ∏ p : places, if p.1 ∈ B then D p.1 (fs p) else x p.1) := by
  have key := restrictedTrace_pad coord U ev w dflt hunit Q D Ebad c hQ places fs
  have h2 : ∏ p : places, (if p.1 ∈ B then (1 : ℂ) else D p.1 (dflt p.1)) =
      ∏ p ∈ places \ B, D p (dflt p) := by
    refine (Finset.prod_coe_sort places
      (fun p => if p ∈ B then (1 : ℂ) else D p (dflt p))).trans ?_
    rw [← Finset.prod_sdiff hB, Finset.prod_eq_one (s := B) (fun p hp => by simp only [hp, ↓reduceIte]), mul_one]
    exact Finset.prod_congr rfl fun p hp => by
      simp only [(Finset.mem_sdiff.mp hp).2, ↓reduceIte]
  have h1 : ∏ p : places, D p.1 (fs p) =
      (∏ p : places, if p.1 ∈ B then D p.1 (fs p) else x p.1) *
        ∏ p ∈ places \ B, D p (dflt p) := by
    rw [← h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ B
    · simp only [hp, ↓reduceIte, mul_one]
    · simp only [hp, ↓reduceIte]
      exact hx p hp
  have h3 : ∏ p ∈ places \ B, D p (dflt p) = ∏ p ∈ (places \ B) ∩ Ebad, D p (dflt p) :=
    (Finset.prod_subset Finset.inter_subset_left fun p hp hnp =>
      hm1 p fun hE => hnp (Finset.mem_inter.mpr ⟨hp, hE⟩)).symm
  have hsets : Ebad \ B = (Ebad \ places) ∪ ((places \ B) ∩ Ebad) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hE, hnB⟩
      by_cases hp : p ∈ places
      · exact Or.inr ⟨⟨hp, hnB⟩, hE⟩
      · exact Or.inl ⟨hE, hp⟩
    · rintro (⟨hE, hn⟩ | ⟨⟨_, hnB⟩, hE⟩)
      · exact ⟨hE, fun h => hn (hB h)⟩
      · exact ⟨hE, hnB⟩
  have hdisj : Disjoint (Ebad \ places) ((places \ B) ∩ Ebad) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp').1).1
  have hval : c * (∏ p ∈ Ebad \ B, D p (dflt p)) *
        (∏ p : places, if p.1 ∈ B then D p.1 (fs p) else x p.1) =
      c * (∏ p : places, D p.1 (fs p)) * ∏ p ∈ Ebad \ places, D p (dflt p) := by
    rw [h1, hsets, Finset.prod_union hdisj, ← h3]
    ring
  rw [hval]
  exact key

end RestrictedPadding

open RestrictedPadding

/-- **Uniform local weights of the traces and twisted traces on an irreducible cuspidal
summand of the positive quotient.**

Assume `GroupSchemeCuspidalRestrictedTraceFactorizationStatement`. Let the number field `F`
have decidable equality of finite places, and let the group data, the compact open subgroups
`U v` (compactness `hU`), the Haar measures `μp v`, `μinf`, `ν` and the irreducible summand
`P` of the cuspidal space `S` satisfy the hypotheses of that statement. Then there are the
same data as in its conclusion, `ρ p` on `V p`, `σ` on `H` and a finite set `Ebad`, with its
clauses 1–8 unchanged, and with its two trace clauses in the following form. Write `1_p` for
`TestFunction.subgroupIndicator (U p) (hU p)`.

9. There is a real `c > 0` such that for all finite sets `B ⊆ places` of finite places, every
   `μinf`-integrable `finf` with `σf = ∫ finf(g) σ(g) dμinf(g)` trace class, every family
   `fs p` of Schwartz–Bruhat functions on `G(F_p)`, `p ∈ places`, and every `x` from the
   finite places to `ℂ` with
   `Character.distribution (μp p) (ρ p) (hρ p) (fs p) =
     x p * Character.distribution (μp p) (ρ p) (hρ p) 1_p` for `p ∈ places`, `p ∉ B`: if
   `f g = finf (g_∞) * ∏_{p ∈ places} fs p (g_p) * 1[∀ v ∉ places, g_v ∈ U v]` is
   `ν`-integrable and the compression to `P` of `R_S(f)` is trace class, its trace is
   `c * (∏_{p ∈ Ebad \ B} Character.distribution (μp p) (ρ p) (hρ p) 1_p) * operatorTrace σf *
     ∏_{p ∈ places} (if p ∈ B then Character.distribution (μp p) (ρ p) (hρ p) (fs p) else x p)`.
10. For `Θ`, `θ v`, `θinf` as in clause 10 of the factorization statement whose twisting
   operator `I_Θ` maps `P` into `P`, there are `A p`, `Ainf` and a finite set `Ebad' ⊇ Ebad`
   with the properties stated there, and a complex `c' ≠ 0`, such that for `B ⊆ places`,
   `finf`, `fs` and `f` as in 9 and every `x` with
   `twistedDistribution (μp p) (ρ p) (hρ p) (A p) (fs p) =
     x p * twistedDistribution (μp p) (ρ p) (hρ p) (A p) 1_p` for `p ∈ places`, `p ∉ B`: if
   the compression to `P` of the compression to `S` of `R(f) ∘ I_Θ` is trace class, its trace
   is `c' * (∏_{p ∈ Ebad' \ B} twistedDistribution (μp p) (ρ p) (hρ p) (A p) 1_p) *
     operatorTrace (σf ∘L Ainf) *
     ∏_{p ∈ places} (if p ∈ B then twistedDistribution (μp p) (ρ p) (hρ p) (A p) (fs p)
       else x p)`.

In both clauses `places` need not contain the exceptional set, and the constant and the
exceptional set do not depend on `B`, `places`, `fs` or `x`. -/
def GroupSchemeCuspidalRestrictedTraceUniformWeightsStatement : Prop :=
  GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u} →
  ∀ (F : Type u) [Field F] [NumberField F] [DecidableEq (Langlands.Global.FinitePlace F)]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
    [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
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
    ∀ (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
      (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure],
    let S := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
    let πc := fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
    ∀ (P : Submodule ℂ S) [CompleteSpace P], P ≠ ⊥ →
      (∀ (a : AdelicGroupPoints F G), ∀ x ∈ P, πc a x ∈ P) →
      (∀ Q : Submodule ℂ S, Q ≤ P → IsClosed (Q : Set S) →
        (∀ (a : AdelicGroupPoints F G), ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P) →
      ∃ (V : Langlands.Global.FinitePlace F → Type u) (_ : ∀ p, AddCommGroup (V p))
        (_ : ∀ p, Module ℂ (V p))
        (ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p))
        (hρ : ∀ p, IsAdmissible (ρ p))
        (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H)
        (σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
        (hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖)
        (hσmeas : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μinf)
        (Ebad : Finset (Langlands.Global.FinitePlace F)),
        (∀ p, (ρ p).IsIrreducible) ∧
        (∀ p, ∃ j₀ : V p →ₗ[ℂ] S, j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧
          ∀ y x, j₀ (ρ p y x) = πc (ofPlace F G (.inr p) y) (j₀ x)) ∧
        (∀ (p : Langlands.Global.FinitePlace F) (V' : Type u) [AddCommGroup V'] [Module ℂ V']
            (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'),
          IsSmooth ρ' → ρ'.IsIrreducible →
          ∀ j : V' →ₗ[ℂ] S, j ≠ 0 → LinearMap.range j ≤ P →
            (∀ y x, j (ρ' y x) = πc (ofPlace F G (.inr p) y) (j x)) →
            ∃ E : V' ≃ₗ[ℂ] V p, ∀ y x, E (ρ' y x) = ρ p y (E x)) ∧
        Langlands.Archimedean.IsContinuousRepresentation σ ∧
        Langlands.Archimedean.IsTopologicallyIrreducible σ ∧
        (∃ jinf : H →ₗᵢ[ℂ] S, (∀ x, jinf x ∈ P) ∧
          ∀ g x, jinf (σ g x) = πc (ofInfinite F G g) (jinf x)) ∧
        (∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
            (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H')),
          Langlands.Archimedean.IsContinuousRepresentation σ' →
          (∀ g x, ‖σ' g x‖ = ‖x‖) →
          Langlands.Archimedean.IsTopologicallyIrreducible σ' →
          ∀ j : H' →L[ℂ] S, j ≠ 0 → (∀ x, j x ∈ P) →
            (∀ g x, j (σ' g x) = πc (ofInfinite F G g) (j x)) →
            ∃ E : H' ≃ₗᵢ[ℂ] H, ∀ g x, E (σ' g x) = σ g (E x)) ∧
        (∀ p ∉ Ebad, μp p (U p) = 1 ∧
          Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1) ∧
        (∃ c : ℝ, 0 < c ∧
          ∀ B places : Finset (Langlands.Global.FinitePlace F), B ⊆ places →
          ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
            let σf : H →L[ℂ] H :=
              Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf
            IsTraceClass σf →
            ∀ (fs : ∀ p : places, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)))
              (x : Langlands.Global.FinitePlace F → ℂ),
              (∀ p : places, p.1 ∉ B →
                Character.distribution (μp p.1) (ρ p.1) (hρ p.1) (fs p) =
                  x p.1 * Character.distribution (μp p.1) (ρ p.1) (hρ p.1)
                    (TestFunction.subgroupIndicator (U p.1) (hU p.1))) →
              let f : AdelicGroupPoints F G → ℂ := fun g =>
                finf (infinite F G g) * (∏ p : places, fs p (atPlace F G (.inr p.1) g)) *
                  Set.indicator {g' : AdelicGroupPoints F G |
                    ∀ v : Langlands.Global.FinitePlace F, v ∉ places →
                      atPlace F G (.inr v) g' ∈ U v}
                    (fun _ => (1 : ℂ)) g
              ∀ hf : Integrable f ν,
                let RPf : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
                  fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf ∘L
                    P.subtypeL
                IsTraceClass (E := (P : Submodule ℂ S)) RPf →
                  operatorTrace (E := (P : Submodule ℂ S)) RPf =
                    (c : ℂ) *
                      (∏ p ∈ Ebad \ B, Character.distribution (μp p) (ρ p) (hρ p)
                        (TestFunction.subgroupIndicator (U p) (hU p))) *
                      operatorTrace σf *
                      ∏ p : places, if p.1 ∈ B then
                        Character.distribution (μp p.1) (ρ p.1) (hρ p.1) (fs p) else x p.1) ∧
        ∀ (Θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
          (hΘ : ∀ x, Θ x ∈ positiveRationalSubgroup F G T i ↔
            x ∈ positiveRationalSubgroup F G T i)
          (hΘμ : MeasurePreserving
            (quotientAutomorphism (positiveRationalSubgroup F G T i) Θ hΘ).symm
            (positiveRationalQuotientHaarMeasure F G T i)
            (positiveRationalQuotientHaarMeasure F G T i))
          (θ : ∀ v : Langlands.Global.FinitePlace F,
            PlaceGroupPoints F G (.inr v) ≃ₜ* PlaceGroupPoints F G (.inr v))
          (θinf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G),
          (∀ v g, atPlace F G (.inr v) (Θ g) = θ v (atPlace F G (.inr v) g)) →
          (∀ v x, Θ (ofPlace F G (.inr v) x) = ofPlace F G (.inr v) (θ v x)) →
          (∀ g, infinite F G (Θ g) = θinf (infinite F G g)) →
          (∀ x, Θ (ofInfinite F G x) = ofInfinite F G (θinf x)) →
          (∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
            ∀ x, θ v x ∈ U v ↔ x ∈ U v) →
          let IΘ := twistOperator (positiveRationalSubgroup F G T i) Θ hΘ
            (positiveRationalQuotientHaarMeasure F G T i) hΘμ
          (∀ x ∈ P, ∃ y ∈ P, (y : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i)) =
            IΘ (x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) →
          ∃ (A : ∀ p, V p →ₗ[ℂ] V p) (Ainf : H →L[ℂ] H)
            (Ebad' : Finset (Langlands.Global.FinitePlace F)),
            (∀ p, Function.Bijective (A p)) ∧
            (∀ p y x, A p (ρ p y x) = ρ p (θ p y) (A p x)) ∧
            Function.Bijective Ainf ∧
            (∀ g x, Ainf (σ g x) = σ (θinf g) (Ainf x)) ∧
            Ebad ⊆ Ebad' ∧
            (∀ p ∉ Ebad', (∀ x, θ p x ∈ U p ↔ x ∈ U p) ∧
              ∀ x ∈ fixedVectors (ρ p) (U p).toSubgroup, A p x = x) ∧
            ∃ c' : ℂ, c' ≠ 0 ∧
              ∀ B places : Finset (Langlands.Global.FinitePlace F), B ⊆ places →
              ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
                let σf : H →L[ℂ] H :=
                  Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf
                IsTraceClass σf →
                ∀ (fs : ∀ p : places, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)))
                  (x : Langlands.Global.FinitePlace F → ℂ),
                  (∀ p : places, p.1 ∉ B →
                    twistedDistribution (μp p.1) (ρ p.1) (hρ p.1) (A p.1) (fs p) =
                      x p.1 * twistedDistribution (μp p.1) (ρ p.1) (hρ p.1) (A p.1)
                        (TestFunction.subgroupIndicator (U p.1) (hU p.1))) →
                  let f : AdelicGroupPoints F G → ℂ := fun g =>
                    finf (infinite F G g) * (∏ p : places, fs p (atPlace F G (.inr p.1) g)) *
                      Set.indicator {g' : AdelicGroupPoints F G |
                        ∀ v : Langlands.Global.FinitePlace F, v ∉ places →
                          atPlace F G (.inr v) g' ∈ U v}
                        (fun _ => (1 : ℂ)) g
                  ∀ hf : Integrable f ν,
                    let Rf := haarQuotientL2IntegratedAction F G T i hi I e hc ν _ hf
                    let BP : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
                      (S.orthogonalProjectionOnto ∘L (Rf ∘L IΘ) ∘L S.subtypeL) ∘L P.subtypeL
                    IsTraceClass (E := (P : Submodule ℂ S)) BP →
                      operatorTrace (E := (P : Submodule ℂ S)) BP =
                        c' *
                          (∏ p ∈ Ebad' \ B, twistedDistribution (μp p) (ρ p) (hρ p) (A p)
                            (TestFunction.subgroupIndicator (U p) (hU p))) *
                          operatorTrace (σf ∘L Ainf) *
                          ∏ p : places, if p.1 ∈ B then
                            twistedDistribution (μp p.1) (ρ p.1) (hρ p.1) (A p.1) (fs p)
                          else x p.1

/-- Take the data of the factorization, then pad each trace formula with unit tests at
the exceptional places; the unit traces are one outside the exceptional set. -/
theorem groupSchemeCuspidalRestrictedTraceUniformWeights :
    GroupSchemeCuspidalRestrictedTraceUniformWeightsStatement.{u} := by
  intro hFact F _ _ _ G _ _ hPD hG T i hi _ I _ e hc _ _ _ _ _ U hU hint hae μp _ hμ μinf _ ν _
    S πc P _ hP hinv hirr
  obtain ⟨V, iV₁, iV₂, ρ, hρ, H, iH₁, iH₂, iH₃, σ, hσnorm, hσmeas, Ebad, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10⟩ := hFact F G hPD hG T i hi I e hc U hU hint hae μp hμ μinf ν P hP hinv hirr
  refine ⟨V, iV₁, iV₂, ρ, hρ, H, iH₁, iH₂, iH₃, σ, hσnorm, hσmeas, Ebad, h1, h2, h3, h4, h5, h6,
    h7, h8, ?_, ?_⟩
  · obtain ⟨c, hc0, h9⟩ := h9
    refine ⟨c, hc0, ?_⟩
    intro B places hB finf hfinf σf hσf fs x hx f hf RPf hRPf
    have hm1 : ∀ p, p ∉ Ebad → Character.distribution (μp p) (ρ p) (hρ p)
        (TestFunction.subgroupIndicator (U p) (hU p)) = 1 := by
      intro p hp
      obtain ⟨hμ1, hfin⟩ := h8 p hp
      have hunit := (unitTwistedTrace (PlaceGroupPoints F G (.inr p)) (V p) (μp p) (ρ p) (hρ p)
        (U p) (hU p) 1).1 (fun y _ => rfl)
      rw [twistedDistribution_one] at hunit
      rw [hunit, measureReal_def, hμ1, ENNReal.toReal_one, hfin]
      norm_num
    have key := restrictedTrace_pad_scalars (A := AdelicGroupPoints F G)
      (X := fun p => PlaceGroupPoints F G (.inr p))
      (T := fun p => SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
      (fun p => atPlace F G (.inr p))
      (fun p => (U p : Set (PlaceGroupPoints F G (.inr p))))
      (fun p t y => t y) (fun g => finf (infinite F G g))
      (fun p => TestFunction.subgroupIndicator (U p) (hU p)) (fun p y => rfl)
      (fun f t => ∀ hf : Integrable f ν,
        IsTraceClass (E := (P : Submodule ℂ S)) (P.orthogonalProjectionOnto ∘L
          fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν f hf ∘L P.subtypeL) →
        operatorTrace (E := (P : Submodule ℂ S)) (P.orthogonalProjectionOnto ∘L
          fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν f hf ∘L P.subtypeL) = t)
      (fun p t => Character.distribution (μp p) (ρ p) (hρ p) t) Ebad ((c : ℂ) * operatorTrace σf)
      (fun places hsub fs hf htc => h9 places hsub finf hfinf hσf fs hf htc)
      hm1 B places hB fs x hx hf hRPf
    exact key.trans (by ring)
  · intro Θ hΘ hΘμ θ θinf hθ₁ hθ₂ hθ₃ hθ₄ hθU IΘ hIΘ
    obtain ⟨A, Ainf, Ebad', hA₁, hA₂, hA₃, hA₄, hsub, hgood, c', hc', h10⟩ :=
      h10 Θ hΘ hΘμ θ θinf hθ₁ hθ₂ hθ₃ hθ₄ hθU hIΘ
    refine ⟨A, Ainf, Ebad', hA₁, hA₂, hA₃, hA₄, hsub, hgood, c', hc', ?_⟩
    intro B places hB finf hfinf σf hσf fs x hx f hf Rf BP hBP
    have hm1 : ∀ p, p ∉ Ebad' → twistedDistribution (μp p) (ρ p) (hρ p) (A p)
        (TestFunction.subgroupIndicator (U p) (hU p)) = 1 := by
      intro p hp
      obtain ⟨hμ1, hfin⟩ := h8 p fun hE => hp (hsub hE)
      rw [(unitTwistedTrace (PlaceGroupPoints F G (.inr p)) (V p) (μp p) (ρ p) (hρ p)
        (U p) (hU p) (A p)).1 (hgood p hp).2, measureReal_def, hμ1, ENNReal.toReal_one, hfin]
      norm_num
    have key := restrictedTrace_pad_scalars (A := AdelicGroupPoints F G)
      (X := fun p => PlaceGroupPoints F G (.inr p))
      (T := fun p => SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
      (fun p => atPlace F G (.inr p))
      (fun p => (U p : Set (PlaceGroupPoints F G (.inr p))))
      (fun p t y => t y) (fun g => finf (infinite F G g))
      (fun p => TestFunction.subgroupIndicator (U p) (hU p)) (fun p y => rfl)
      (fun f t => ∀ hf : Integrable f ν,
        IsTraceClass (E := (P : Submodule ℂ S)) (P.orthogonalProjectionOnto ∘L
          (S.orthogonalProjectionOnto ∘L
            (haarQuotientL2IntegratedAction F G T i hi I e hc ν f hf ∘L IΘ) ∘L S.subtypeL) ∘L
            P.subtypeL) →
        operatorTrace (E := (P : Submodule ℂ S)) (P.orthogonalProjectionOnto ∘L
          (S.orthogonalProjectionOnto ∘L
            (haarQuotientL2IntegratedAction F G T i hi I e hc ν f hf ∘L IΘ) ∘L S.subtypeL) ∘L
            P.subtypeL) = t)
      (fun p t => twistedDistribution (μp p) (ρ p) (hρ p) (A p) t) Ebad'
      (c' * operatorTrace (σf ∘L Ainf))
      (fun places hsub fs hf htc => h10 places hsub finf hfinf hσf fs hf htc)
      hm1 B places hB fs x hx hf hBP
    exact key.trans (by ring)

end Langlands.TraceFormula
