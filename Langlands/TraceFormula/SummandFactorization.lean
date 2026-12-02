import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement
import Langlands.TraceFormula.SummandTraceAtHeckeTests

/-!
# The factorization data of an irreducible summand of `L²([G])`

The structure `SummandFactorization` bundles the data that
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement` attaches to an irreducible summand `P`
of `L²([G])`: the local components `ρ p`, the archimedean component `σ`, the exceptional set
`Ebad`, the constant `c` and their properties. `nonempty_summandFactorization` extracts the data
from the statement, and `SummandFactorization.c_eq` shows that the constant does not depend on
the summand. See the paired Markdown.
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

/-- The restriction to `G(F_p)` of the right regular representation of `G(𝔸_F)` on the
canonical `L²([G])`. -/
abbrev summandLocalAction (p : Langlands.Global.FinitePlace F) :
    Representation ℂ (PlaceGroupPoints F G (.inr p))
      (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
    (ofPlace F G (.inr p))

variable [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]

/-- The data attached to an irreducible summand `P` of `L²([G])` by the exact restricted tensor
product trace factorization: irreducible admissible local components `ρ p` embedded in `P` and
unique, an irreducible unitary archimedean component `σ` embedded in `P` and unique, a finite
set `Ebad` off which `ρ p` has a line of `U p`-fixed vectors, the Hecke characters of these
lines, and the constant `c > 0`, fixed by the Haar measures, of the trace formula
`tr (P R(f) P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)` for `S ⊇ Ebad`. -/
structure SummandFactorization
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)))
    [CompleteSpace P] where
  /-- The spaces of the local components. -/
  V : Langlands.Global.FinitePlace F → Type
  [addCommGroup : ∀ p, AddCommGroup (V p)]
  [module : ∀ p, Module ℂ (V p)]
  /-- The local components. -/
  ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)
  admissible : ∀ p, IsAdmissible (ρ p)
  /-- The Hilbert space of the archimedean component. -/
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  /-- The archimedean component. -/
  σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H)
  norm_σ : ∀ g x, ‖σ g x‖ = ‖x‖
  measurable_σ : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μinf
  /-- The exceptional finite set of finite places. -/
  Ebad : Finset (Langlands.Global.FinitePlace F)
  /-- The constant of the trace formula. -/
  c : ℝ
  irreducible : ∀ p, (ρ p).IsIrreducible
  embedding : ∀ p, ∃ j₀ : V p →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
    j₀ ≠ 0 ∧ LinearMap.range j₀ ≤ P ∧ ∀ y x, j₀ (ρ p y x) = summandLocalAction hG p y (j₀ x)
  unique : ∀ (p : Langlands.Global.FinitePlace F) (V' : Type) [AddCommGroup V'] [Module ℂ V']
    (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V'),
    IsSmooth ρ' → ρ'.IsIrreducible →
    ∀ j : V' →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
      LinearMap.range j ≤ P → (∀ y x, j (ρ' y x) = summandLocalAction hG p y (j x)) →
      ∃ E : V' ≃ₗ[ℂ] V p, ∀ y x, E (ρ' y x) = ρ p y (E x)
  continuous_σ : Langlands.Archimedean.IsContinuousRepresentation σ
  irreducible_σ : Langlands.Archimedean.IsTopologicallyIrreducible σ
  embedding_σ : ∃ jinf : H →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
    (∀ x, jinf x ∈ P) ∧ ∀ g x, jinf (σ g x) =
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
        (ofInfinite F G g) (jinf x)
  unique_σ : ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ' : InfiniteAdelicGroupPoints F G →* (H' →L[ℂ] H')),
    Langlands.Archimedean.IsContinuousRepresentation σ' →
    (∀ g x, ‖σ' g x‖ = ‖x‖) →
    Langlands.Archimedean.IsTopologicallyIrreducible σ' →
    ∀ j : H' →L[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), j ≠ 0 →
      (∀ x, j x ∈ P) →
      (∀ g x, j (σ' g x) =
        RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
          (ofInfinite F G g) (j x)) →
      ∃ E : H' ≃ₗᵢ[ℂ] H, ∀ g x, E (σ' g x) = σ g (E x)
  spherical : ∀ p ∉ Ebad,
    (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
      ((x : smoothVectors (summandLocalAction hG p)) :
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P ∧ x ≠ 0) ∧
    Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1
  hecke : ∀ p, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1 →
    ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
      (∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
          (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup),
        ((x : smoothVectors (summandLocalAction hG p)) :
          Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P →
        Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
          (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x = χ h • x) ∧
      (∀ h, ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(μp p)) ∧
      (∀ h, χ (star h) = starRingEnd ℂ (χ h)) ∧
      ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
        (x : fixedVectors (ρ p) (U p).toSubgroup),
        Hecke.cornerAction (μp p) (ρ p) (admissible p).1 (U p) (hU p) h x = χ h • x
  c_pos : 0 < c
  measure_eq_one : ∀ p ∉ Ebad, μp p (U p) = 1
  box : ∀ W : Set (InfiniteAdelicGroupPoints F G), MeasurableSet W → μinf W ≠ 0 →
    μinf W ≠ ⊤ →
    (Measure.haar : Measure (AdelicGroupPoints F G))
        {y | infinite F G y ∈ W ∧ ∀ p, atPlace F G (.inr p) y ∈ U p} =
      ENNReal.ofReal c * μinf W * ∏ p ∈ Ebad, μp p (U p)
  trace_formula : ∀ S : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ S →
    ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
      let σf : H →L[ℂ] H :=
        Langlands.Analysis.integratedIsometricAction μinf σ norm_σ measurable_σ finf hfinf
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
                ∏ p ∈ S, Character.distribution (μp p) (ρ p) (admissible p) (fs p)

attribute [instance] SummandFactorization.addCommGroup SummandFactorization.module
  SummandFactorization.normedAddCommGroup SummandFactorization.innerProductSpace
  SummandFactorization.completeSpace

/-- The exact restricted tensor product trace factorization gives the factorization data of
every irreducible summand. -/
theorem nonempty_summandFactorization
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hae : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (hvol : ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, μp v (U v) = 1)
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P) :
    Nonempty (SummandFactorization hG U hU μp μinf P) := by
  obtain ⟨V, _, _, ρ, hρ, H, _, _, _, σ, hσnorm, hσmeas, Ebad, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, c, hc, hone, hbox, hform⟩ := hfact F G hG U hU hint hae μp hvol μinf P hP
  exact ⟨⟨V, ρ, hρ, H, σ, hσnorm, hσmeas, Ebad, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hone,
    hbox, hform⟩⟩

variable {hG U hU μp μinf}

/-- **The constant of the trace formula does not depend on the summand.** The constant is
fixed by the volume of a box: the products of the volumes `μp p (U p)` over the two exceptional
sets both equal the product over their union, because the volumes are `1` off either set. -/
theorem SummandFactorization.c_eq
    {P P' : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))}
    [CompleteSpace P] [CompleteSpace P']
    (D : SummandFactorization hG U hU μp μinf P) (D' : SummandFactorization hG U hU μp μinf P') :
    D.c = D'.c := by
  classical
  obtain ⟨W⟩ := (inferInstance :
    Nonempty (TopologicalSpace.PositiveCompacts (InfiniteAdelicGroupPoints F G)))
  have hWm : MeasurableSet (W : Set (InfiniteAdelicGroupPoints F G)) :=
    W.isCompact.isClosed.measurableSet
  have hW0 : μinf (W : Set (InfiniteAdelicGroupPoints F G)) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior μinf W.interior_nonempty).ne'
  have hWtop : μinf (W : Set (InfiniteAdelicGroupPoints F G)) ≠ ⊤ :=
    W.isCompact.measure_lt_top.ne
  have h1 := D.box W hWm hW0 hWtop
  have h2 := D'.box W hWm hW0 hWtop
  have hp1 : ∏ p ∈ D.Ebad, μp p (U p) = ∏ p ∈ D.Ebad ∪ D'.Ebad, μp p (U p) :=
    Finset.prod_subset Finset.subset_union_left fun p _ hp => D.measure_eq_one p hp
  have hp2 : ∏ p ∈ D'.Ebad, μp p (U p) = ∏ p ∈ D.Ebad ∪ D'.Ebad, μp p (U p) :=
    Finset.prod_subset Finset.subset_union_right fun p _ hp => D'.measure_eq_one p hp
  have hB0 : ∏ p ∈ D.Ebad ∪ D'.Ebad, μp p (U p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ =>
      ((U p).isOpen.measure_pos (μp p) ⟨1, (U p).one_mem⟩).ne'
  have hBtop : ∏ p ∈ D.Ebad ∪ D'.Ebad, μp p (U p) ≠ ⊤ :=
    ENNReal.prod_ne_top fun p _ => (hU p).measure_lt_top.ne
  rw [hp1] at h1
  rw [hp2, h1] at h2
  have h3 : ENNReal.ofReal D.c * μinf (W : Set (InfiniteAdelicGroupPoints F G)) =
      ENNReal.ofReal D'.c * μinf (W : Set (InfiniteAdelicGroupPoints F G)) :=
    (ENNReal.mul_left_inj hB0 hBtop).mp h2
  have h4 : ENNReal.ofReal D.c = ENNReal.ofReal D'.c := (ENNReal.mul_left_inj hW0 hWtop).mp h3
  exact (ENNReal.ofReal_eq_ofReal_iff D.c_pos.le D'.c_pos.le).mp h4

omit [μinf.IsHaarMeasure] in
/-- The embedding of a local component into the summand is injective. -/
theorem SummandFactorization.exists_injective_embedding
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F) :
    ∃ j₀ : D.V p →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
      Function.Injective j₀ ∧ LinearMap.range j₀ ≤ P ∧
        ∀ y x, j₀ (D.ρ p y x) = summandLocalAction hG p y (j₀ x) := by
  obtain ⟨j₀, hj0, hrange, hint⟩ := D.embedding p
  have := D.irreducible p
  refine ⟨j₀, ?_, hrange, hint⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero
    (LinearMap.intertwiningMap_of_isIntertwiningMap (D.ρ p) (summandLocalAction hG p) j₀
      hint) with h | h
  · exact h
  · exact absurd (congrArg Representation.IntertwiningMap.toLinearMap h) hj0

omit [μinf.IsHaarMeasure] in
/-- If the local component at `p` has a line of `U p`-fixed vectors, then the summand contains
a nonzero `U p`-fixed smooth vector of the local action. -/
theorem SummandFactorization.exists_fixed_smooth_vector
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1) :
    ∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
      ((x : smoothVectors (summandLocalAction hG p)) :
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P ∧ x ≠ 0 := by
  obtain ⟨j₀, hinj, hrange, hint⟩ := D.exists_injective_embedding p
  have hex : ∃ y : fixedVectors (D.ρ p) (U p).toSubgroup, y ≠ 0 := by
    by_contra hne
    push Not at hne
    have : Subsingleton (fixedVectors (D.ρ p) (U p).toSubgroup) :=
      ⟨fun a b => by rw [hne a, hne b]⟩
    rw [Module.finrank_zero_of_subsingleton] at hp
    exact zero_ne_one hp
  obtain ⟨y, hy⟩ := hex
  have hyfix : ∀ k : (U p).toSubgroup, D.ρ p (k : PlaceGroupPoints F G (.inr p)) y = y :=
    fun k => y.2 k
  have hfix : ∀ k : (U p).toSubgroup,
      summandLocalAction hG p (k : PlaceGroupPoints F G (.inr p)) (j₀ y) = j₀ y := fun k => by
    rw [← hint, hyfix k]
  have hsm : j₀ y ∈ smoothVectors (summandLocalAction hG p) := ⟨U p, hfix⟩
  refine ⟨⟨⟨j₀ y, hsm⟩, fun k => Subtype.ext (hfix k)⟩, hrange ⟨y, rfl⟩, ?_⟩
  intro h0
  apply hy
  have h1 : j₀ y = 0 := congrArg (fun x : fixedVectors (smoothPart (summandLocalAction hG p))
    (U p).toSubgroup => ((x : smoothVectors (summandLocalAction hG p)) :
      Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) h0
  exact Subtype.ext (hinj (h1.trans (map_zero j₀).symm))

/-- The character by which the Hecke algebra of `U p` acts on the line of `U p`-fixed vectors of
the local component at `p`. -/
def SummandFactorization.heckeCharacter
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1) :
    Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ :=
  (D.hecke p hp).choose

omit [μinf.IsHaarMeasure] in
/-- The Hecke algebra acts by `heckeCharacter` on the fixed smooth vectors in the summand. -/
theorem SummandFactorization.cornerAction_smooth
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup)
    (hx : ((x : smoothVectors (summandLocalAction hG p)) :
      Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P) :
    Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
        (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x =
      D.heckeCharacter p hp h • x :=
  (D.hecke p hp).choose_spec.1 h x hx

omit [μinf.IsHaarMeasure] in
/-- The Hecke character is bounded by the `L¹` norm. -/
theorem SummandFactorization.norm_heckeCharacter_le
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p)) :
    ‖D.heckeCharacter p hp h‖ ≤ ∫ g, ‖h g‖ ∂(μp p) :=
  (D.hecke p hp).choose_spec.2.1 h

omit [μinf.IsHaarMeasure] in
/-- The Hecke character is compatible with the involutions. -/
theorem SummandFactorization.heckeCharacter_star
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p)) :
    D.heckeCharacter p hp (star h) = starRingEnd ℂ (D.heckeCharacter p hp h) :=
  (D.hecke p hp).choose_spec.2.2.1 h

omit [μinf.IsHaarMeasure] in
/-- The Hecke algebra acts by `heckeCharacter` on the fixed vectors of the local component. -/
theorem SummandFactorization.cornerAction_local
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace F)
    (hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (x : fixedVectors (D.ρ p) (U p).toSubgroup) :
    Hecke.cornerAction (μp p) (D.ρ p) (D.admissible p).1 (U p) (hU p) h x =
      D.heckeCharacter p hp h • x :=
  (D.hecke p hp).choose_spec.2.2.2 h x

omit [μinf.IsHaarMeasure] in
open Classical in
/-- **The trace of a summand at Hecke tests.** Let `T₀ ⊆ S` be finite sets of finite places such
that for `p ∉ T₀` the subgroup `U p` has volume one and the `U p`-fixed vectors of the local
component at `p` have dimension `0` or `1`. Let `f` be a restricted tensor product whose factors
at `p ∈ S \ T₀` are Hecke elements `h p`. If the fixed vectors form a line at every `p ∉ T₀`, the
trace of the compression of `R(f)` to the summand is
`c · tr σ(f_∞) · ∏_{p ∈ T₀} Θ_p(f_p) · ∏_{p ∈ S \ T₀} χ_p(h_p)`; otherwise it is zero. -/
theorem SummandFactorization.operatorTrace_compression_heckeTests
    {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P]
    (D : SummandFactorization hG U hU μp μinf P)
    (T₀ S : Finset (Langlands.Global.FinitePlace F)) (hTS : T₀ ⊆ S)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints F G (.inr p))) = 1)
    (hdich : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (h : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass
      (Langlands.Analysis.integratedIsometricAction μinf D.σ D.norm_σ D.measurable_σ finf hfinf))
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
      if hl : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1 then
        (D.c : ℂ) *
          operatorTrace (Langlands.Analysis.integratedIsometricAction μinf D.σ D.norm_σ
            D.measurable_σ finf hfinf) *
          (∏ p ∈ T₀, Character.distribution (μp p) (D.ρ p) (D.admissible p) (fs p)) *
          ∏ p ∈ (S \ T₀).attach,
            D.heckeCharacter p (hl p (Finset.mem_sdiff.mp p.2).2) (h p)
      else 0 := by
  have hvol' : ∀ p ∉ T₀, (μp p).real (U p : Set (PlaceGroupPoints F G (.inr p))) = 1 := by
    intro p hp
    rw [Measure.real, hvol p hp, ENNReal.toReal_one]
  split_ifs with hl
  · let χ : ∀ p, Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) → ℂ := fun p h =>
      if hp : Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1 then
        D.heckeCharacter p hp h else 0
    have hχ : ∀ p ∉ T₀, ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
        (x : fixedVectors (D.ρ p) (U p).toSubgroup),
        Hecke.cornerAction (μp p) (D.ρ p) (D.admissible p).1 (U p) (hU p) h x = χ p h • x := by
      intro p hp h x
      simp only [χ, hl p hp, ↓reduceDIte]
      exact D.cornerAction_local p (hl p hp) h x
    rw [operatorTrace_compression_heckeTests_of_fixedLines hG U hU μp μinf P D.ρ D.admissible D.σ
      D.norm_σ D.measurable_σ D.Ebad D.c D.trace_formula T₀ S hTS hvol' hl χ hχ h finf hfinf hσf
      fs hfs f hfdef hf hRP]
    congr 1
    rw [← Finset.prod_attach (S \ T₀)]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [χ, hl p (Finset.mem_sdiff.mp p.2).2, ↓reduceDIte]
  · push Not at hl
    obtain ⟨p₀, hp₀T, hp₀⟩ := hl
    have hzero : Module.finrank ℂ (fixedVectors (D.ρ p₀) (U p₀).toSubgroup) = 0 :=
      (hdich p₀ hp₀T).resolve_right hp₀
    have hp₀E : p₀ ∈ D.Ebad := by
      by_contra hE
      exact hp₀ (D.spherical p₀ hE).2
    exact operatorTrace_compression_heckeTests_of_finrank_eq_zero hG U hU μp μinf P D.ρ
      D.admissible D.σ D.norm_σ D.measurable_σ D.Ebad D.c D.trace_formula T₀ S p₀ hp₀T hp₀E hzero
      h finf hfinf hσf fs hfs f hfdef hf hRP

end Langlands.TraceFormula
