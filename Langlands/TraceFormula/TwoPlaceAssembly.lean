import Langlands.TraceFormula.TwoPlaceOutput
import Langlands.TraceFormula.TwoPlaceFibreFiniteness
import Langlands.TraceFormula.TwoPlaceBaseSummand
import Langlands.TraceFormula.CompactQuotientSummandExpansion
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceLocalModel
import Langlands.JacquetLanglands.TransferInputs.AuxiliarySupercuspidalTest
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof
import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.JacquetLanglands.DivisionMatchingIntegralProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationReduction

/-!
# The two-place trace identity at the arithmetic local models

This module assembles the global comparison of a division algebra with `GL_n` into the two-place
trace identity at the arithmetic local models (`TwoPlaceLocalModelTraceIdentity`), assuming the
statements on which the comparison rests. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (IsEllipticSupported HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance twoPlaceAssemblyIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceAssemblySmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance twoPlaceAssemblyMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance twoPlaceAssemblyBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance twoPlaceAssemblyInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance twoPlaceAssemblyInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option maxHeartbeats 409600000 in
/-- **The two-place trace identity at the arithmetic local models, from the global
comparison.** Assume the cuspidal trace comparison of a division algebra with `GL_n`
(`DivisionAlgebraCuspidalProductTraceComparisonStatement`), the spectral expansion and strong
multiplicity one for `GL_n` (`GeneralLinearCuspidalTestSpectralExpansionStatement`), the exact
restricted tensor product trace factorization
(`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`), the finiteness of relative Hecke
classes (`DivisionAlgebraRelativeHeckeClassFinitenessStatement`), the local genericity of
cuspidal summands of `L²([GL_n])` and the archimedean character separation and trace class
statements. Then the two-place trace identity holds at the arithmetic local models. -/
theorem twoPlaceLocalModelTraceIdentity_of_inputs
    (hGT : DivisionAlgebraCuspidalProductTraceComparisonStatement)
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement)
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hfin :
      Langlands.Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement)
    (hgen : Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0}) :
    TwoPlaceLocalModelTraceIdentity := by
  intro K _ _ A _ _ _ _ v w u n hn1 hvw hvu hwu hAn hunit hv hw hsplitAt hsInf D _ _ _ _ _ _ t B
    hB hBa hχ
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  classical
  -- the global algebra and groups; the ring structure of `A` is the only structure on `A` in the
  -- context (nontriviality is recorded as `0 ≠ 1`, not as an instance), so that its unit group
  -- scheme is formed as in the modules applied below
  have hnt : (0 : A) ≠ 1 := by
    have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by rw [hAn]; positivity)
    exact zero_ne_one
  have hsimple : Fact (IsSimpleRing A) := ⟨
    letI : Nontrivial A := ⟨⟨0, 1, hnt⟩⟩
    letI : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun x =>
      (em (x = 0)).elim Or.inr fun hx => Or.inl (hunit x hx)
    inferInstance⟩
  have hD : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis K A)) :=
    letI := hsimple.out
    FiniteAlgebraUnits.isConnectedReductive K A _
  have hG : IsConnectedReductive
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) :=
    GroupScheme.GeneralLinear.isConnectedReductiveStatement K (Fin (r + 1))
  have hX : CompactSpace (RestrictionSplitCentre.CanonicalQuotient K
      (FiniteAlgebraUnits.groupScheme (Module.finBasis K A))) :=
    letI : Nontrivial A := ⟨⟨0, 1, hnt⟩⟩
    (Langlands.Global.divisionAlgebraUnitsCompactQuotient K A hunit hD).2.1
  -- the local division algebras at `v` and `w`
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (FiniteCompletion K v) D
  let Δ₂ := FiniteCompletion K w ⊗[K] A
  let : TopologicalSpace Δ₂ := moduleTopology (FiniteCompletion K w) Δ₂
  have : IsModuleTopology (FiniteCompletion K w) Δ₂ := ⟨rfl⟩
  have : FiniteDimensional (FiniteCompletion K w) Δ₂ :=
    inferInstanceAs (FiniteDimensional (FiniteCompletion K w) (FiniteCompletion K w ⊗[K] A))
  have : Algebra.IsCentral (FiniteCompletion K w) Δ₂ :=
    letI := hsimple.out
    Langlands.CentralSimple.isCentral_baseChange K A (FiniteCompletion K w)
  have hΔ₂ : Module.finrank (FiniteCompletion K w) Δ₂ = (r + 1) ^ 2 :=
    Module.finrank_baseChange.trans hAn
  have : Nontrivial Δ₂ :=
    Module.nontrivial_of_finrank_pos (R := FiniteCompletion K w) (by rw [hΔ₂]; positivity)
  let : DivisionRing Δ₂ := DivisionRing.ofIsUnitOrEqZero fun x =>
    (em (x = 0)).elim Or.inr fun hx => Or.inl (hw x hx)
  have : IsTopologicalRing Δ₂ := IsModuleTopology.isTopologicalRing (FiniteCompletion K w) Δ₂
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  let : MeasurableSpace Δ₂ˣ := borel _
  have : BorelSpace Δ₂ˣ := ⟨rfl⟩
  -- the Haar measures at `v` and `w`
  obtain ⟨-, hlc₁, -⟩ := divisionPlace_topology_of_division K A v D t
  obtain ⟨-, hlc₂, -⟩ := divisionPlace_topology_of_division K A w Δ₂ AlgEquiv.refl
  let ν₁ : Measure (PlaceGroupPoints K (FiniteAlgebraUnits.groupScheme (Module.finBasis K A))
    (.inr v)) := Measure.haar
  let ν₂ : Measure (PlaceGroupPoints K (FiniteAlgebraUnits.groupScheme (Module.finBasis K A))
    (.inr w)) := Measure.haar
  let μ₁ := (splitLocalHaar K (r + 1) v).map (splitLocalChart K (r + 1) v)
  let μ₂ := (splitLocalHaar K (r + 1) w).map (splitLocalChart K (r + 1) w)
  let μ'₁ := ν₁.map (finiteAlgebraLocalChartContinuousEquiv K A v t)
  let μ'₂ := ν₂.map (finiteAlgebraLocalChartContinuousEquiv K A w (AlgEquiv.refl : Δ₂ ≃ₐ[_] Δ₂))
  have hμ₁H : μ₁.IsHaarMeasure := (splitLocalChart K (r + 1) v).isHaarMeasure_map _
  have hμ₂H : μ₂.IsHaarMeasure := (splitLocalChart K (r + 1) w).isHaarMeasure_map _
  have hμ'₁H : μ'₁.IsHaarMeasure :=
    (finiteAlgebraLocalChartContinuousEquiv K A v t).isHaarMeasure_map _
  have hμ'₂H : μ'₂.IsHaarMeasure :=
    (finiteAlgebraLocalChartContinuousEquiv K A w (AlgEquiv.refl : Δ₂ ≃ₐ[_] Δ₂)).isHaarMeasure_map _
  -- the cuspidal trace comparison
  obtain ⟨s, sInf, U', c, hc, hunif, hev, hU', hU's, hbox, hGT'⟩ :=
    hGT K A (r + 1) hAn hD hG v w hvw D t Δ₂ AlgEquiv.refl μ₁ μ'₁ μ₂ μ'₂
      (fun p h₁ h₂ => hsplitAt p h₁ h₂) hsInf
  -- the topology of the local groups
  have htopD := divisionPlace_topology K A (r + 1) D t Δ₂ AlgEquiv.refl s
  have : ∀ p : Langlands.Global.FinitePlace K, TotallyDisconnectedSpace
      (PlaceGroupPoints K (FiniteAlgebraUnits.groupScheme (Module.finBasis K A)) (.inr p)) :=
    fun p => (htopD p).2.2
  have : ∀ p : Langlands.Global.FinitePlace K, TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
    fun p => (splitPlace_topology K (r + 1) p).2.2
  -- the spectral expansions
  obtain ⟨J, P₂, hP₂c, hirr₂, hcusp₂, hexp₂, hsmo⟩ := hsplit K (r + 1) hG
  obtain ⟨I, P₁, hP₁c, -, hirr₁, hsum₁, hexp₁⟩ := exists_compactQuotientSummandExpansion hD hX
  -- the Haar measures of the factorizations
  have : ν₁.IsHaarMeasure := by
    have := hlc₁
    infer_instance
  have : ν₂.IsHaarMeasure := by
    have := hlc₂
    infer_instance
  have hdlH : ∀ p, (divisionLocalHaar K A U' hU' v w ν₁ ν₂ p).IsHaarMeasure :=
    isHaarMeasure_divisionLocalHaar U' hU' ν₁ ν₂ hvw
  let μinf₂ : Measure (InfiniteAdelicGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))) := Measure.haar
  let μinf₁ := μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1)).trans
    (divisionInfiniteChart K A (r + 1) sInf).symm)
  have hμinf₁H : μinf₁.IsHaarMeasure :=
    ((GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1)).trans
      (divisionInfiniteChart K A (r + 1) sInf).symm).isHaarMeasure_map _
  -- the factorization data of the summands
  have hvol₁ : ∀ᶠ p in Filter.cofinite, divisionLocalHaar K A U' hU' v w ν₁ ν₂ p
      (divisionCompSubgroup K A U' hU' p : Set (PlaceGroupPoints K
        (FiniteAlgebraUnits.groupScheme (Module.finBasis K A)) (.inr p))) = 1 := by
    refine Filter.eventually_cofinite.mpr
      ((({v, w} : Finset (Langlands.Global.FinitePlace K)) : Set _).toFinite.subset
        fun p hp => ?_)
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    exact hp (divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ h.1 h.2)
  have hfac₁ := fun i => nonempty_summandFactorization (hG := hD)
    (U := divisionCompSubgroup K A U' hU') (hU := fun p => (hU' p).2)
    (μp := divisionLocalHaar K A U' hU' v w ν₁ ν₂) (μinf := μinf₁) hfact hunif hev hvol₁ (P₁ i)
    (hirr₁ i)
  have hfac₂ := fun j => nonempty_summandFactorization (hG := hG)
    (U := splitIntegralSubgroup K (r + 1)) (hU := isCompact_splitIntegralSubgroup K (r + 1))
    (μp := splitLocalHaar K (r + 1)) (μinf := μinf₂) hfact
    (isUniformlyIntegral_splitIntegralSubgroup K (r + 1))
    (eventually_mem_splitIntegralSubgroup K (r + 1))
    (Filter.Eventually.of_forall fun p => splitLocalHaar_integral K (r + 1) p) (P₂ j) (hirr₂ j)
  let D₁ := fun i => Classical.choice (hfac₁ i)
  let D₂ := fun j => Classical.choice (hfac₂ j)
  -- the base summand
  obtain ⟨ω, hωB, k, hk, hωk⟩ := hχ
  obtain ⟨i₀, πu, χu, hπirr, hπsc, hπχ, hb₁, hb₂, hbu, hinf⟩ :=
    exists_twoPlaceBaseSummand r (by omega) hnt hunit hD hX P₁ hsum₁
      (fun i g x hx => (hirr₁ i).2.2.1 g x hx) D₁ v w u hvw hvu hwu D t B hB hBa ω ⟨k, hk, hωk⟩
      hωB Δ₂ AlgEquiv.refl (s u hvu.symm hwu.symm)
  -- the finite set of places
  let T₀ : Finset (Langlands.Global.FinitePlace K) := (D₁ i₀).Ebad ∪ {v, w, u}
  have hp₁ : v ∈ T₀ := by simp [T₀]
  have hp₂ : w ∈ T₀ := by simp [T₀]
  have hu : u ∈ T₀ := by simp [T₀]
  let i₀' : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup K A U' hU' p).toSubgroup) = 1} :=
    ⟨i₀, fun p hp => ((D₁ i₀).spherical p fun h => hp (Finset.mem_union_left _ h)).2⟩
  -- the fibres
  have hfin₁ := finite_twoPlaceDivisionFibre (hU's := hU's) hfin inferInstance hAn hunit hv hw
    P₁ hirr₁ hsum₁ D₁ sInf hp₁ hp₂ i₀' hinf
  have hsub₂ := subsingleton_twoPlaceSplitFibre (hU's := hU's) D₁ P₂ hsmo D₂ sInf hp₁ hp₂ i₀'
  -- the local fields at `u` and `v`
  let := FiniteCompletion.valuativeRel u
  have := FiniteCompletion.isNonarchimedeanLocalField u
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion K u) (r + 1)
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion K u) (r + 1)
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion K u) (r + 1)
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  -- the auxiliary test at `u`
  obtain ⟨φ, hφ, hφ1, hφ0⟩ := exists_auxiliarySupercuspidalTest.{0, 0, 0} (Nat.succ_pos r)
    πu.representation hπsc hπirr χu hπχ
    ((splitLocalHaar K (r + 1) u).map (splitLocalChart K (r + 1) u))
  show HasTwoPlaceTraceIdentity (FiniteCompletion K v) D r B
  have hμinf₂H : μinf₂.IsHaarMeasure := inferInstance
  exact twoPlaceTraceIdentity_of_global (hU's := hU's) (hP₂c := hP₂c) (hP₁c := hP₁c)
    (hdlH := hdlH) (hμ₁H := hμ₁H) (hμ₂H := hμ₂H) (hμ'₁H := hμ'₁H) (hμ'₂H := hμ'₂H)
    (hμinf₂H := hμinf₂H) (hμinf₁H := hμinf₁H) harch htc hvw D t Δ₂ AlgEquiv.refl μ₁ rfl μ₂ rfl
    μ'₁ rfl μ'₂ rfl sInf c hc hbox hGT' P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ rfl D₁ D₂ hp₁ hp₂ i₀' u hu
    hvu.symm hwu.symm r rfl hΔ₂ hirr₂ hcusp₂ hgen hfin₁ hsub₂ πu.representation hπsc.1 χu hπχ φ hφ
    hφ1 hφ0 hbu B hb₁ hb₂ rfl rfl

universe u uV uW

/-- **The two-place character identity from the global comparison.** The two-place character
identity (`DivisionTwoPlaceIdentityStatement`) follows from the cuspidal trace comparison of a
division algebra with `GL_n`, the spectral expansion and strong multiplicity one for the cuspidal
`L²([GL_n])`, the exact restricted tensor product trace factorization, the finiteness of
relative Hecke classes, the local genericity of cuspidal summands of `L²([GL_n])` and the
archimedean trace class statement. -/
theorem divisionTwoPlaceIdentity_of_inputs
    (hGT : DivisionAlgebraCuspidalProductTraceComparisonStatement)
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement)
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hfin :
      Langlands.Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement)
    (hgen : Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0}) :
    DivisionTwoPlaceIdentityStatement.{u, uV, uW} :=
  divisionTwoPlaceIdentity_of_localModels divisionMatchingIntegral
    (twoPlaceLocalModelTraceIdentity_of_inputs hGT hsplit hfact hfin hgen
      (archimedeanUnitaryCharacterSeparation_of_traceClass.{0, 0, 0, 0} htc htc) htc)

end Langlands.TraceFormula
