import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationStatement
import Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof
import Langlands.TraceFormula.RestrictedTensor.Twisted
import Langlands.TraceFormula.RestrictedTensor.AlmostUnramified
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalCompactnessProof

/-!
# Proof of the restricted tensor product trace factorization on a cuspidal summand

`groupSchemeCuspidalRestrictedTraceFactorization` proves
`GroupSchemeCuspidalRestrictedTraceFactorizationStatement`. The generic modules
`Langlands.TraceFormula.RestrictedTensor.*` treat an irreducible isometric action of `G(𝔸_F)`
on a Hilbert space with local factors whose occurrences separate operators. Here they are
applied to the right action on an irreducible summand `P` of the cuspidal space, with the
local factors of `groupSchemeCuspidalIsotypicTraceFactorization`.
-/

noncomputable section

universe u uA uE uV uG

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

namespace RestrictedTensor

section Generic

/-- An isometry `J` of a Hilbert space with a topologically irreducible action `π`, twisting `π`
by an automorphism `Θ`, is surjective: its range is closed, invariant and nonzero unless the
space is zero. -/
theorem surjective_of_twist {A : Type uA} [Group A] {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : A →* (E →L[ℂ] E))
    (hirr : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ a, ∀ x ∈ N, π a x ∈ N) →
      N = ⊥ ∨ N = ⊤)
    (Θ : A ≃* A) (J : E →L[ℂ] E) (hJn : ∀ x, ‖J x‖ = ‖x‖)
    (hJ : ∀ a x, J (π a x) = π (Θ a) (J x)) : Function.Surjective J := by
  let L : E →ₗᵢ[ℂ] E := { J.toLinearMap with norm_map' := hJn }
  have hclosed : IsClosed (LinearMap.range J.toLinearMap : Set E) := by
    rw [LinearMap.coe_range]
    exact L.isometry.antilipschitzWith.isClosed_range L.isometry.uniformContinuous
  have hinv : ∀ a, ∀ x ∈ LinearMap.range J.toLinearMap,
      π a x ∈ LinearMap.range J.toLinearMap := by
    rintro a _ ⟨z, rfl⟩
    refine ⟨π (Θ.symm a) z, ?_⟩
    change J (π (Θ.symm a) z) = π a (J z)
    rw [hJ, MulEquiv.apply_symm_apply]
  intro y
  rcases hirr _ hclosed hinv with h | h
  · refine ⟨y, ?_⟩
    have hJ0 : ∀ x, J x = 0 := fun x => by
      have hx : J x ∈ LinearMap.range J.toLinearMap := ⟨x, rfl⟩
      rw [h] at hx
      exact (Submodule.mem_bot ℂ).mp hx
    have hy0 : y = 0 := by rw [← norm_eq_zero, ← hJn, hJ0, norm_zero]
    rw [hJ0, hy0]
  · have hy : y ∈ LinearMap.range J.toLinearMap := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hx⟩

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] {V : Type uV} [AddCommGroup V]
  [Module ℂ V] {ρ : Representation ℂ Gv V}

omit [TopologicalSpace Gv] in
/-- On a one-dimensional fixed space, every fixed vector is a multiple of a nonzero one. -/
theorem exists_smul_of_fixedLine {K : Subgroup Gv}
    (hK : Module.finrank ℂ (fixedVectors ρ K) = 1) {w : V} (hw : w ∈ fixedVectors ρ K)
    (hw0 : w ≠ 0) {x : V} (hx : x ∈ fixedVectors ρ K) : ∃ c : ℂ, x = c • w := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w, hw⟩ : fixedVectors ρ K)
    (fun h => hw0 (congrArg Subtype.val h))).mp hK ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- A `θ`-twisted endomorphism of `ρ`, for `θ` preserving `K`, preserves the `K`-fixed
vectors. -/
theorem twist_mem_fixedVectors {K : Subgroup Gv} (θ : Gv ≃ₜ* Gv) (hθK : ∀ x, θ x ∈ K ↔ x ∈ K)
    (A : V →ₗ[ℂ] V) (hA : ∀ g x, A (ρ g x) = ρ (θ g) (A x)) {x : V}
    (hx : x ∈ fixedVectors ρ K) : A x ∈ fixedVectors ρ K := by
  rw [fixedVectors, Representation.mem_invariants] at hx ⊢
  intro k
  have hk : θ.symm k ∈ K := (hθK _).mp (by rw [ContinuousMulEquiv.apply_symm_apply]; exact k.2)
  have h := hA (θ.symm k) x
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  change ρ k (A x) = A x
  rw [← h]
  congr 1
  exact hx ⟨_, hk⟩

end Generic

section Summand

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]

set_option maxHeartbeats 4000000 in
/-- **Restricted tensor product trace factorization on an irreducible summand.** Let `πc` be a
unitary action of `G(𝔸_F)` on a Hilbert space `E` with continuous orbit maps whose integrated
operators of compactly supported continuous functions are compact, and let `P` be a nonzero
closed invariant irreducible subspace with an occurrence of an irreducible admissible `ρ p` at
every finite place. Let the `U v` be compact and uniformly integral, with every adelic point in
`U v` at all but finitely many `v`, let `μp v (U v) = 1` for all but finitely many `v`, and let
`μinf` and `ν` be Haar measures. Then `P` has an archimedean factor `σ` realized in `P` and
making `P` isotypic, and a finite set `Ebad` outside which `μp p (U p) = 1` and the
`U p`-fixed vectors of `ρ p` form a line. The trace factorization with unit tails holds with a
constant `c > 0` for `μinf`-integrable `finf` with `σ(finf)` trace class, Schwartz–Bruhat
`fs p` and `ν`-integrable assembled `f`. For an automorphism `Θ` acting through topological
automorphisms `θ v` and `θinf` of the local and archimedean groups, with `θ v` preserving `U v`
for all but finitely many `v`, an isometry `IP` of `P` twisting the action by `Θ`, and
bijective local twisted intertwiners `Av p`, the twisted trace factorization holds (under the
same test hypotheses) with twisted intertwiners `A p` (normalized on the fixed lines off a
finite set `Ebad'`) and `Ainf`. -/
theorem exists_summand_factorization
    (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (hμ : ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, μp v (U v) = 1)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (πc : AdelicGroupPoints F G →* (E →L[ℂ] E))
    (hπSinner : ∀ a x y, inner ℂ (πc a x) (πc a y) = inner ℂ x y)
    (hπSn : ∀ a x, ‖πc a x‖ = ‖x‖) (hπSc : ∀ x, Continuous fun a => πc a x)
    (hcompactS : ∀ (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (Langlands.Analysis.integratedIsometricAction Measure.haar πc hπSn
        (fun x => (hπSc x).aestronglyMeasurable) f hf))
    (P : Submodule ℂ E) [CompleteSpace P] (hP0 : P ≠ ⊥)
    (hPinv : ∀ (a : AdelicGroupPoints F G), ∀ x ∈ P, πc a x ∈ P)
    (hPirr : ∀ Q : Submodule ℂ E, Q ≤ P → IsClosed (Q : Set E) →
      (∀ (a : AdelicGroupPoints F G), ∀ x ∈ Q, πc a x ∈ Q) → Q = ⊥ ∨ Q = P)
    {V : Langlands.Global.FinitePlace F → Type u} [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] (ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p))
    (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
    (hocc : ∀ p, ∃ j₀ : V p →ₗ[ℂ] E, j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧
      ∀ y x, j₀ (ρ p y x) = πc (ofPlace F G (.inr p) y) (j₀ x)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H)
      (σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
      (hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖)
      (hσmeas : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μinf)
      (Ebad : Finset (Langlands.Global.FinitePlace F)),
      Langlands.Archimedean.IsContinuousRepresentation σ ∧
      Langlands.Archimedean.IsTopologicallyIrreducible σ ∧
      (∃ jinf : H →ₗᵢ[ℂ] E, (∀ x, jinf x ∈ P) ∧
        ∀ g x, jinf (σ g x) = πc (ofInfinite F G g) (jinf x)) ∧
      (∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
          (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H')),
        Langlands.Archimedean.IsContinuousRepresentation σ' →
        (∀ g x, ‖σ' g x‖ = ‖x‖) →
        Langlands.Archimedean.IsTopologicallyIrreducible σ' →
        ∀ j : H' →L[ℂ] E, j ≠ 0 → (∀ x, j x ∈ P) →
          (∀ g x, j (σ' g x) = πc (ofInfinite F G g) (j x)) →
          ∃ J : H' ≃ₗᵢ[ℂ] H, ∀ g x, J (σ' g x) = σ g (J x)) ∧
      (∀ p ∉ Ebad, μp p (U p) = 1 ∧
        Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1) ∧
      (∃ c : ℝ, 0 < c ∧
        ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ places →
        ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
          let σf : H →L[ℂ] H :=
            Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf
          IsTraceClass σf →
          ∀ fs : ∀ p : places, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)),
            let f : AdelicGroupPoints F G → ℂ := fun g =>
              finf (infinite F G g) * (∏ p : places, fs p (atPlace F G (.inr p.1) g)) *
                Set.indicator {g' : AdelicGroupPoints F G |
                  ∀ v : Langlands.Global.FinitePlace F, v ∉ places →
                    atPlace F G (.inr v) g' ∈ U v}
                  (fun _ => (1 : ℂ)) g
            ∀ hf : Integrable f ν,
              let RPf : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
                Langlands.Analysis.integratedIsometricAction ν πc hπSn
                  (fun x => (hπSc x).aestronglyMeasurable) f hf ∘L P.subtypeL
              IsTraceClass RPf →
                operatorTrace RPf =
                  (c : ℂ) * operatorTrace σf *
                    ∏ p : places, Character.distribution (μp p.1) (ρ p.1) (hρ p.1) (fs p)) ∧
      ∀ (Θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
        (θ : ∀ v : Langlands.Global.FinitePlace F,
          PlaceGroupPoints F G (.inr v) ≃ₜ* PlaceGroupPoints F G (.inr v))
        (θinf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G),
        (∀ v g, atPlace F G (.inr v) (Θ g) = θ v (atPlace F G (.inr v) g)) →
        (∀ v x, Θ (ofPlace F G (.inr v) x) = ofPlace F G (.inr v) (θ v x)) →
        (∀ g, infinite F G (Θ g) = θinf (infinite F G g)) →
        (∀ x, Θ (ofInfinite F G x) = ofInfinite F G (θinf x)) →
        (∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
          ∀ x, θ v x ∈ U v ↔ x ∈ U v) →
        ∀ IP : P →L[ℂ] P, (∀ x, ‖IP x‖ = ‖x‖) →
        (∀ a x, IP (IsotypicTrace.restrictAction πc P hPinv a x) =
          IsotypicTrace.restrictAction πc P hPinv (Θ a) (IP x)) →
        ∀ Av : ∀ p, V p →ₗ[ℂ] V p, (∀ p, Function.Bijective (Av p)) →
        (∀ p y x, Av p (ρ p y x) = ρ p (θ p y) (Av p x)) →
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
            ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad' ⊆ places →
            ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
              let σf : H →L[ℂ] H :=
                Langlands.Analysis.integratedIsometricAction μinf σ hσnorm hσmeas finf hfinf
              IsTraceClass σf →
              ∀ fs : ∀ p : places, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)),
                let f : AdelicGroupPoints F G → ℂ := fun g =>
                  finf (infinite F G g) * (∏ p : places, fs p (atPlace F G (.inr p.1) g)) *
                    Set.indicator {g' : AdelicGroupPoints F G |
                      ∀ v : Langlands.Global.FinitePlace F, v ∉ places →
                        atPlace F G (.inr v) g' ∈ U v}
                      (fun _ => (1 : ℂ)) g
                ∀ hf : Integrable f ν,
                  let BP : P →L[ℂ] P := (P.orthogonalProjectionOnto ∘L
                    Langlands.Analysis.integratedIsometricAction ν πc hπSn
                      (fun x => (hπSc x).aestronglyMeasurable) f hf ∘L P.subtypeL) ∘L IP
                  IsTraceClass BP →
                    operatorTrace BP =
                      c' * operatorTrace (σf ∘L Ainf) *
                        ∏ p : places, Langlands.BaseChange.twistedDistribution (μp p.1)
                          (ρ p.1) (hρ p.1) (A p.1) (fs p) := by
  classical
  -- the action on `P`
  let π := IsotypicTrace.restrictAction πc P hPinv
  have hπn : ∀ a x, ‖π a x‖ = ‖x‖ := fun a x => hπSn a x
  have hπc : ∀ x, Continuous fun a => π a x := fun x => (hπSc x).subtype_mk _
  have hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y :=
    IsotypicTrace.restrictAction_inner πc P hPinv hπSinner
  have hirrE := IsotypicTrace.restrictAction_irreducible πc P hPinv hPirr
  obtain ⟨x0, hx0P, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hx0 : (⟨x0, hx0P⟩ : P) ≠ 0 := fun h => hx00 (congrArg Subtype.val h)
  -- compactness of the integrated operators on `P`
  have hcompact : ∀ (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (Langlands.Analysis.integratedIsometricAction Measure.haar π hπn
        (fun x => (hπc x).aestronglyMeasurable) f hf) := by
    intro f hf
    rw [← IsotypicTrace.compression_integratedIsometricAction πc P hPinv Measure.haar hπSn
      (fun x => (hπSc x).aestronglyMeasurable) hπn (fun x => (hπc x).aestronglyMeasurable) f hf]
    exact ((hcompactS f hf).comp_clm P.subtypeL).clm_comp P.orthogonalProjectionOnto
  -- occurrences separate operators
  have hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p) := by
    intro p
    obtain ⟨j₀, hj₀0, hj₀P, hj₀⟩ := hocc p
    let j₀P : V p →ₗ[ℂ] P := j₀.codRestrict P (fun x => hj₀P ⟨x, rfl⟩)
    have hj₀occ : IsOccurrence π (ofPlace F G (.inr p)) (ρ p) j₀P := fun y x =>
      Subtype.ext (hj₀ y x)
    have hj₀P0 : j₀P ≠ 0 := by
      intro h
      apply hj₀0
      refine LinearMap.ext fun x => ?_
      exact congrArg (fun f : V p →ₗ[ℂ] P => (f x : E)) h
    exact RestrictedTensor.occurrencesSeparate π (ofPlace F G (.inr p)) (ρ p) hπinner
      (IsotypicTrace.exists_split F G p) hirrE (hirr p) j₀P hj₀occ hj₀P0
  -- the finite set `Ebad`
  have hfin1 := finite_finrank_fixedVectors_ne_one U π hUc hint hev hπn hπc hcompact hρ hirr hsep
    hx0
  have hfin2 : {v | ¬ μp v (U v) = 1}.Finite := Filter.eventually_cofinite.mp hμ
  obtain ⟨S0, hS0⟩ := exists_tailProjection_ne_zero U π hUc hint hπn hπc hx0
  let Ebad := S0 ∪ hfin1.toFinset ∪ hfin2.toFinset
  have hdim : ∀ p ∉ Ebad, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_left _ (Finset.mem_union_right _ (hfin1.mem_toFinset.mpr h)))
  have hμU : ∀ p ∉ Ebad, μp p (U p) = 1 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr h))
  have h0 : tailProjection U π Ebad ≠ 0 := by
    intro h
    apply hS0
    rw [← tailProjection_comp_of_subset U (π := π) (show S0 ⊆ Ebad from fun q hq =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hq)), h, ContinuousLinearMap.zero_comp]
  -- rank-one data and the archimedean factor
  obtain ⟨ψ, w, hψw, he, hunit⟩ := exists_rankOneData U hUc μp hρ hirr Ebad hdim
  let M0 := unitSpace U μp π hπn hπc hρ Ebad ψ w
  let σ := unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he
  have hσn : ∀ g x, ‖σ g x‖ = ‖x‖ := unitAction_norm U μp π hπn hπc hρ Ebad ψ w hirr hsep he
  have : SecondCountableTopologyEither (InfiniteAdelicGroupPoints F G) M0 :=
    secondCountableTopologyEither_of_left _ _
  have hσmeas : ∀ x : M0, AEStronglyMeasurable (fun g => σ g x) μinf := fun x =>
    (unitAction_continuous U μp π hπn hπc hρ Ebad ψ w hirr hsep he x).aestronglyMeasurable
  -- the compression of an integrated operator to `P`
  have hRP : ∀ (f : AdelicGroupPoints F G → ℂ) (hf : Integrable f ν)
      (f' : AdelicGroupPoints F G → ℂ) (hf' : Integrable f' ν), f = f' →
      P.orthogonalProjectionOnto ∘L Langlands.Analysis.integratedIsometricAction ν πc hπSn
          (fun x => (hπSc x).aestronglyMeasurable) f hf ∘L P.subtypeL =
        Langlands.Analysis.integratedIsometricAction ν π hπn
          (fun x => (hπc x).aestronglyMeasurable) f' hf' := by
    intro f hf f' hf' hff'
    subst hff'
    exact IsotypicTrace.compression_integratedIsometricAction πc P hPinv ν hπSn
      (fun x => (hπSc x).aestronglyMeasurable) hπn (fun x => (hπc x).aestronglyMeasurable) f hf
  refine ⟨M0, inferInstance, inferInstance, inferInstance, σ, hσn, hσmeas, Ebad, ?_, ?_, ?_, ?_,
    fun p hp => ⟨hμU p hp, hdim p hp⟩, ?_, ?_⟩
  · -- continuity at `∞`
    exact unitAction_isContinuousRepresentation U μp π hπn hπc hρ Ebad ψ w hirr hsep he
  · -- irreducibility at `∞`
    exact unitAction_isTopologicallyIrreducible U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he
      hunit hev hirrE h0
  · -- realization at `∞`
    exact ⟨P.subtypeₗᵢ.comp M0.subtypeₗᵢ, fun x => (x : P).2, fun g x => rfl⟩
  · -- isotypy at `∞`
    intro H' _ _ _ σ' _ hσ'n hσ'irr j hj0 hjP hj
    let jP : H' →L[ℂ] P := j.codRestrict P hjP
    have hjP0 : jP ≠ 0 := by
      intro h
      apply hj0
      refine ContinuousLinearMap.ext fun x => ?_
      exact congrArg (fun f : H' →L[ℂ] P => (f x : E)) h
    exact unitAction_isotypy U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit hev hirrE h0
      σ' hσ'n hσ'irr jP hjP0 (fun g x => Subtype.ext (hj g x))
  · -- trace factorization
    obtain ⟨κ, hκ, htr⟩ := exists_unitTrace_factorization U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep
      hψw he hunit hint hev μinf ν hμU
    refine ⟨κ, hκ, ?_⟩
    intro places hsub finf hfinf σf hσf fs f hf RPf _
    let fs' : ∀ p : Langlands.Global.FinitePlace F,
        SchwartzBruhat (PlaceGroupPoints F G (.inr p)) :=
      fun p => if h : p ∈ places then fs ⟨p, h⟩ else 0
    have hfs' : ∀ p : places, fs' p.1 = fs p := fun p => dite_eq_left_of_eq_true (eq_true p.2)
    let f' : AdelicGroupPoints F G → ℂ := fun g => finf (infinite F G g) *
      (∏ p : places, fs' p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : AdelicGroupPoints F G |
        ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v} (fun _ => (1 : ℂ)) g
    have hfeq : f = f' := by
      funext g
      simp only [f, f', hfs']
    have hf' : Integrable f' ν := hfeq ▸ hf
    change operatorTrace (P.orthogonalProjectionOnto ∘L
      Langlands.Analysis.integratedIsometricAction ν πc hπSn
        (fun x => (hπSc x).aestronglyMeasurable) f hf ∘L P.subtypeL) = _
    rw [hRP f hf f' hf' hfeq, (htr places hsub finf hfinf hσf fs' hf').2,
      ← Finset.prod_coe_sort places]
    exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun p _ => by rw [hfs'])
  · -- twisted trace factorization
    intro Θ θ θinf hθ hθof hθinf hθofinf hUθev IP hIPn hIPcov Av hAvbij hAveq
    have hIPsurj : Function.Surjective IP :=
      surjective_of_twist π hirrE Θ IP hIPn hIPcov
    let IPe : P ≃ₗᵢ[ℂ] P := LinearIsometryEquiv.ofSurjective ⟨IP.toLinearMap, hIPn⟩ hIPsurj
    let Iinv : P →L[ℂ] P := IPe.symm.toLinearIsometry.toContinuousLinearMap
    have hIinv : ∀ x, IP (Iinv x) = x := fun x => IPe.apply_symm_apply x
    have hIinv' : ∀ x, Iinv (IP x) = x := fun x => IPe.symm_apply_apply x
    have hI : ∀ a, IP ∘L π a = π (Θ a) ∘L IP := fun a => by
      ext1 x
      exact hIPcov a x
    have hfin3 : {v | ¬ ∀ x, θ v x ∈ U v ↔ x ∈ U v}.Finite := Filter.eventually_cofinite.mp hUθev
    let Ebad' := Ebad ∪ hfin3.toFinset
    have hsub' : Ebad ⊆ Ebad' := Finset.subset_union_left
    have hUθ : ∀ p ∉ Ebad', ∀ x, θ p x ∈ U p ↔ x ∈ U p := fun p hp => by
      by_contra h
      exact hp (Finset.mem_union_right _ (hfin3.mem_toFinset.mpr h))
    have hwfix : ∀ p ∉ Ebad, w p ∈ fixedVectors (ρ p) (U p).toSubgroup := fun p hp =>
      (isRankOneAt_of_eq_heckeAction (μp p) (hρ p).1 (U p) (hUc p) (hψw p) (hunit p hp)).1
    have hw0 : ∀ p, w p ≠ 0 := fun p h => by
      have h1 := hψw p
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    -- normalization on the fixed lines
    have hlam : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ (p ∉ Ebad' → Av p (w p) = c • w p) := by
      intro p
      by_cases hp : p ∈ Ebad'
      · exact ⟨1, one_ne_zero, fun h => absurd hp h⟩
      · have hpb : p ∉ Ebad := fun h => hp (hsub' h)
        obtain ⟨c, hc⟩ := exists_smul_of_fixedLine (hdim p hpb) (hwfix p hpb) (hw0 p)
          (twist_mem_fixedVectors (θ p) (hUθ p hp) (Av p) (hAveq p) (hwfix p hpb))
        refine ⟨c, fun hc0 => hw0 p ((hAvbij p).1 ?_), fun _ => hc⟩
        rw [hc, hc0, zero_smul, map_zero]
    choose lam hlam0 hlamw using hlam
    let Aρ : ∀ p, V p ≃ₗ[ℂ] V p := fun p => LinearEquiv.ofBijective ((lam p)⁻¹ • Av p)
      ⟨fun x y hxy => (hAvbij p).1 (smul_right_injective (V p) (inv_ne_zero (hlam0 p)) hxy),
        fun y => by
          obtain ⟨x, hx⟩ := (hAvbij p).2 (lam p • y)
          refine ⟨x, ?_⟩
          rw [LinearMap.smul_apply, hx, smul_smul, inv_mul_cancel₀ (hlam0 p), one_smul]⟩
    have hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x) := fun p g x => by
      change (lam p)⁻¹ • Av p (ρ p g x) = ρ p (θ p g) ((lam p)⁻¹ • Av p x)
      rw [hAveq, map_smul]
    have hAw : ∀ p ∉ Ebad', Aρ p (w p) = w p := fun p hp => by
      change (lam p)⁻¹ • Av p (w p) = w p
      rw [hlamw p hp, smul_smul, inv_mul_cancel₀ (hlam0 p), one_smul]
    obtain ⟨κ, hκ, htr⟩ := exists_unitTwistedTrace_factorization U hUc μp π hπn hπc hρ Ebad ψ w
      hirr hsep hψw he hunit Θ θ hθof IP hI Aρ hA hsub' hUθ hint hev μinf ν hμU hAw
    refine ⟨fun p => (Aρ p).toLinearMap,
      unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA hsub' IP,
      Ebad', fun p => (Aρ p).bijective, hA, ?_, ?_, hsub', fun p hp => ⟨hUθ p hp, ?_⟩,
      (κ : ℂ), Complex.ofReal_ne_zero.mpr hκ.ne', ?_⟩
    · exact unitTwistAction_bijective U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit
        Θ θ θinf.toMulEquiv hθ hθof hθinf IP Iinv hIPn hIinv hIinv' hI Aρ hA hsub' hUθ
    · intro g x
      exact unitTwistAction_intertwine U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit
        Θ θ θinf.toMulEquiv hθofinf IP hI Aρ hA hsub' g x
    · intro x hx
      have hpb : p ∉ Ebad := fun h => hp (hsub' h)
      obtain ⟨d, rfl⟩ := exists_smul_of_fixedLine (hdim p hpb) (hwfix p hpb) (hw0 p) hx
      rw [LinearEquiv.coe_coe, map_smul, hAw p hp]
    · intro places hsub finf hfinf σf hσf fs f hf BP _
      let fs' : ∀ p : Langlands.Global.FinitePlace F,
          SchwartzBruhat (PlaceGroupPoints F G (.inr p)) :=
        fun p => if h : p ∈ places then fs ⟨p, h⟩ else 0
      have hfs' : ∀ p : places, fs' p.1 = fs p := fun p => dite_eq_left_of_eq_true (eq_true p.2)
      let f' : AdelicGroupPoints F G → ℂ := fun g => finf (infinite F G g) *
        (∏ p : places, fs' p.1 (atPlace F G (.inr p.1) g)) *
        Set.indicator {g' : AdelicGroupPoints F G |
          ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v} (fun _ => (1 : ℂ)) g
      have hfeq : f = f' := by
        funext g
        simp only [f, f', hfs']
      have hf' : Integrable f' ν := hfeq ▸ hf
      change operatorTrace ((P.orthogonalProjectionOnto ∘L
        Langlands.Analysis.integratedIsometricAction ν πc hπSn
          (fun x => (hπSc x).aestronglyMeasurable) f hf ∘L P.subtypeL) ∘L IP) = _
      rw [hRP f hf f' hf' hfeq, (htr places hsub finf hfinf hσf fs' hf').2,
        ← Finset.prod_coe_sort places]
      exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun p _ => by rw [hfs'])

end Summand

end RestrictedTensor

open RestrictedTensor

set_option maxHeartbeats 1000000 in
/-- **Restricted tensor product trace factorization on an irreducible cuspidal summand.**

The local factors `ρ p` with their realizations and isotypy come from
`groupSchemeCuspidalIsotypicTraceFactorization`; everything else is
`RestrictedTensor.exists_summand_factorization` for the right action on the cuspidal space, whose
integrated operators are compact by `groupSchemeFullAEL2CuspidalCompactness`, with the twisting
operator `I_Θ` restricted to `P` and the local twisted intertwiners of
`groupSchemeCuspidalIsotypicTraceFactorization`. -/
theorem groupSchemeCuspidalRestrictedTraceFactorization :
    GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ _ _ _ _ U hUc hint hev μp _ hμ μinf _ ν _ S πc P _
    hP0 hPinv hPirr
  classical
  have : SecondCountableTopologyEither (AdelicGroupPoints F G) S :=
    secondCountableTopologyEither_of_left _ _
  have hπSinner : ∀ a x y, inner ℂ (πc a x) (πc a y) = inner ℂ x y := fun a x y =>
    (fullAEL2CuspidalRightTranslate F G hPD hG T i hi I e hc a).inner_map_map x y
  have hπSn : ∀ a x, ‖πc a x‖ = ‖x‖ :=
    norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  have hπSc : ∀ x, Continuous fun a => πc a x :=
    fun x => (fullAEL2CuspidalOrbitMap F G hPD hG T i hi I e hc x).continuous
  -- the local factors
  have hloc := fun p : Langlands.Global.FinitePlace F =>
    groupSchemeCuspidalIsotypicTraceFactorization F G hPD hG T i hi I e hc p (μp p) ν P hP0
      hPinv hPirr
  choose V instV instM ρ hρ hirr hocc hiso _ htw using hloc
  obtain ⟨H, iH₁, iH₂, iH₃, σ, hσn, hσmeas, Ebad, hcont, hirrσ, hreal, hisoσ, hbad, htr,
      htwist⟩ :=
    exists_summand_factorization U hUc hint hev μp hμ μinf ν πc hπSinner hπSn hπSc
      (fun f hf => groupSchemeFullAEL2CuspidalCompactness F G hPD hG T i hi I e hc f hf)
      P hP0 hPinv hPirr ρ hρ hirr hocc
  refine ⟨V, instV, instM, ρ, hρ, H, iH₁, iH₂, iH₃, σ, hσn, hσmeas, Ebad, hirr, hocc, hiso,
    hcont, hirrσ, hreal, hisoσ, hbad, htr, ?_⟩
  -- twisted trace factorization
  intro Θ hΘ hΘμ θ θinf hθ hθof hθinf hθofinf hUθev IΘ hIP
  let μQ := positiveRationalQuotientHaarMeasure F G T i
  let hR := haarQuotientMeasureRightInvariant F G T i hi I e hc
  -- the twisting operator on `P`
  let IP : P →L[ℂ] P := IsotypicTrace.nestedRestrict S P IΘ
  have hIPval : ∀ x : P, (((IP x : P) : S) : Lp ℂ 2 μQ) = IΘ ((x : S) : Lp ℂ 2 μQ) :=
    IsotypicTrace.nestedRestrict_val S P IΘ hIP
  have hIPn : ∀ x, ‖IP x‖ = ‖x‖ := by
    intro x
    have h := norm_twistOperator_apply (positiveRationalSubgroup F G T i) Θ hΘ μQ hΘμ
      ((x : S) : Lp ℂ 2 μQ)
    change ‖IΘ _‖ = _ at h
    rw [← hIPval] at h
    simpa only [Submodule.norm_coe] using h
  have hIPcov : ∀ a x, IP (IsotypicTrace.restrictAction πc P hPinv a x) =
      IsotypicTrace.restrictAction πc P hPinv (Θ.toMonoidHom a) (IP x) :=
    IsotypicTrace.nestedRestrict_covariant S P IΘ hIP
      (fun a => (quotientL2RightTranslate F G T i μQ hR a).toContinuousLinearMap) πc
      (fun a x => rfl) hPinv Θ.toMonoidHom
      (fun a x =>
        IsotypicTrace.twistOperator_quotientL2RightTranslate F G T i μQ hR Θ hΘ hΘμ a x)
  -- the local twisted intertwiners
  have htw' := fun p => htw p Θ hΘ hΘμ (θ p) (hθ p) (hθof p) hIP
  choose Av hAvbij hAveq _ using htw'
  obtain ⟨A, Ainf, Ebad', hAbij, hAeq, hAinfbij, hAinfeq, hsub', hfix, c', hc'0, htr'⟩ :=
    htwist Θ.toMulEquiv θ θinf hθ hθof hθinf hθofinf hUθev IP hIPn hIPcov Av hAvbij hAveq
  refine ⟨A, Ainf, Ebad', hAbij, hAeq, hAinfbij, hAinfeq, hsub', hfix, c', hc'0, ?_⟩
  intro places hsub finf hfinf σf hσf fs f hf Rf BP hTC
  have hBP : BP = (P.orthogonalProjectionOnto ∘L
      fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf ∘L P.subtypeL) ∘L IP :=
    IsotypicTrace.nested_compression_comp S P IΘ hIP Rf
      (fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf)
      (fullAEL2CuspidalIntegratedAction_val F G hPD hG T i hi I e hc ν _ hf)
  rw [hBP] at hTC ⊢
  exact htr' places hsub finf hfinf hσf fs hf hTC

end Langlands.TraceFormula
