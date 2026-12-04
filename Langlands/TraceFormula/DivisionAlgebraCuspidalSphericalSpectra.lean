import Langlands.TraceFormula.DivisionAlgebraCuspidalMatchingTrace
import Langlands.TraceFormula.DivisionAlgebraTraceHaar
import Langlands.TraceFormula.TwoSidedHeckeIsolation

/-! # Spherical Hecke isolation for matching cuspidal tests -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis.OperatorIdeals Langlands.Hecke
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Automorphic.GeneralLinearLocalChart
open FiniteAlgebraUnits.PlaceChart (placeChart)
open ArchimedeanUnitary

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance cuspidalSphericalSpectraGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalSphericalSpectraGeneralLinearSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "P" => Langlands.Global.FinitePlace E
set_option hygiene false in
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Dₚ" => fun p : P => PlaceGroupPoints E D (Sum.inr p)
local notation "GLₚ" => fun p : P => PlaceGroupPoints E GLₙ (Sum.inr p)
set_option hygiene false in
local notation "Mₚ" => fun p : P => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)
set_option hygiene false in
local notation "Hₚ" => fun p : P => Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r

section SphericalAlgebra

variable (p : P)

local notation "MatrixGL" => FiniteLocalGL E (r + 1) p
local instance sphericalProjectionMatrixTopology : TopologicalSpace MatrixGL := canonicalTopology E r p
local instance sphericalProjectionMatrixTopologicalGroup : IsTopologicalGroup MatrixGL :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance sphericalProjectionMatrixMeasurable : MeasurableSpace MatrixGL := borel _
local instance sphericalProjectionMatrixBorel : BorelSpace MatrixGL := ⟨rfl⟩
local instance sphericalProjectionMatrixHaar :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

private abbrev sphericalHeckeSemiring : Semiring (Hₚ p) := inferInstance

private abbrev sphericalHeckeAlgebra : Algebra ℂ (Hₚ p) := inferInstance

end SphericalAlgebra

local instance cuspidalSphericalSpectraDivisionTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (Dₚ p) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

local instance cuspidalSphericalSpectraGeneralLinearTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (GLₚ p) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

local instance cuspidalSphericalSpectraInfiniteMeasurable : MeasurableSpace (InfiniteAdelicGL E (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace E (r + 1)

local instance cuspidalSphericalSpectraInfiniteBorel : BorelSpace (InfiniteAdelicGL E (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace E (r + 1)

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance cuspidalSphericalSpectraLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance cuspidalSphericalSpectraRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance cuspidalSphericalSpectraLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance cuspidalSphericalSpectraRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (C : DivisionAlgebraTraceData A r p₁ p₂)
  {hPD : ParabolicDynamicStatement.{0}}
  {hD : IsConnectedReductive D} {hG : IsConnectedReductive GLₙ}
  (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ)
  [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]

set_option hygiene false in
local notation "eD" => finiteAlgebraInfiniteChart A C.infinite
set_option hygiene false in
local notation "eG" => GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)
set_option hygiene false in
local notation "μD" => C.divisionTraceHaar t₁ t₂ ν₁ ν₂
set_option hygiene false in
local notation "hUG" => isCompact_integralOpenSubgroup E r
set_option hygiene false in
local notation "L2D" => Lp ℂ 2 (canonicalMeasure E D)
set_option hygiene false in
local notation "L2G" => Lp ℂ 2 (canonicalMeasure E GLₙ)

set_option hygiene false in
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG

local instance cuspidalSphericalSpectraComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG).completeSpace_coe

variable {I J : Type} {Q : I → Submodule ℂ L2D} {R : J → Submodule ℂ L2G}
  [∀ i, CompleteSpace (Q i)] [∀ j, CompleteSpace (R j)]
  (Dfac : ∀ i, RestrictedTraceSummand hD C.level C.compact μD (archimedeanChartHaar eD) (Q i))
  (Gfac : ∀ j, RestrictedTraceSummand hG (integralOpenSubgroup E r) hUG
    (localHaar E r) (archimedeanChartHaar eG) (R j))
  [∀ j, CompleteSpace (Submodule.comap (Cusp).subtype (R j))]
  (Ω : Finset P) (hΩ : C.exceptional ⊆ Ω)
  (fInf : ArchimedeanGL.SmoothCompactKernel E (r + 1))
  (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
  (f₁ : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat Δ₂ˣ)

section

set_option quotPrecheck false

set_option hygiene false in
local notation "W" => {p : P // p ∉ Ω}
set_option hygiene false in
local notation "DFixed" => {i : I // (Dfac i).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "GFixed" => {j : J // (Gfac j).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "outside" => fun p : W => fun hp => p.2 (hΩ hp)
set_option hygiene false in
local notation "DC" => fun p : W => C.sphericalChart t₁ t₂ ν₁ ν₂ p (outside p)
set_option hygiene false in
local notation "GC" => fun p : W => SphericalTraceChart.ofGeneralLinear E r p
set_option hygiene false in
local notation "χD" => fun (i : DFixed) (p : W) => (Dfac i).sphericalCharacter (i.2 p p.2) (DC p)
set_option hygiene false in
local notation "χG" => fun (j : GFixed) (p : W) => (Gfac j).sphericalCharacter (j.2 p p.2) (GC p)
set_option hygiene false in
local notation "DClass" => fun j₀ : GFixed => {i : DFixed // ∀ p : W, χD i p = χG j₀ p}
set_option hygiene false in
local notation "GClass" => fun j₀ : GFixed => {j : GFixed // ∀ p : W, χG j p = χG j₀ p}
set_option hygiene false in
local notation "Dinf" => fun x => fInf.1.1 (eD x)
set_option hygiene false in
local notation "Ginf" => fun x => fInf.1.1 (eG x)
set_option hygiene false in
local notation "DTest" => fun fs => divisionLocalTests A C.split fs
  (TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁)
  (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂)
set_option hygiene false in
local notation "weightD" => fun i => (Dfac i).spectralWeight Ω Dinf
  (integrable_archimedeanKernel_pullback eD fInf) (DTest floc)
set_option hygiene false in
local notation "weightG" => fun j => (C.scale : ℂ) * (Gfac j).spectralWeight Ω Ginf
  (integrable_archimedeanKernel_pullback eG fInf) (generalLinearLocalTests floc)

variable (hQ : IsHilbertSum ℂ (fun i => Q i) (fun i => (Q i).subtypeₗᵢ))
  (hRD : ∀ j, R j ≤ Cusp)
  (hR : IsHilbertSum ℂ (fun j => Submodule.comap (Cusp).subtype (R j))
    (fun j => (Submodule.comap (Cusp).subtype (R j)).subtypeₗᵢ))
  (hArch : ArchimedeanUnitaryTraceClassStatement.{0, 0})
  (hM : C.HasCuspidalMatchingTraces A hPD hD hG t₁ t₂ (matrixTraceHaar E r p₁) ν₁ (matrixTraceHaar E r p₂) ν₂)
  (h₁ : IsCuspidalMatchingTestPair (matrixTraceHaar E r p₁) ν₁ (floc p₁) f₁)
  (h₂ : IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc p₂) f₂)

include hQ hRD hR hArch hM h₁ h₂

/-- Inserting a finite set of spherical Hecke tests multiplies each summand's
coefficient by its corresponding spherical characters. The resulting sums agree
by the matching trace identity. -/
theorem hasSum_matchingCuspidalSphericalSpectra (T : Finset W) (a : (p : W) → Hₚ p) :
    ∃ s : ℂ,
      HasSum (fun i : DFixed => weightD i * ∏ p ∈ T, χD i p (a p)) s ∧
      HasSum (fun j : GFixed => weightG j * ∏ p ∈ T, χG j p (a p)) s := by
  let S := Ω ∪ Finset.map (Function.Embedding.subtype (· ∉ Ω)) T
  let floc' := withSphericalFactors Ω floc a
  have hCS : C.exceptional ⊆ S := hΩ.trans Finset.subset_union_left
  have hleft : IsCuspidalMatchingTestPair (matrixTraceHaar E r p₁) ν₁ (floc' p₁) f₁ := by
    dsimp only [floc']
    rwa [withSphericalFactors_of_mem Ω floc a (hΩ C.left_mem)]
  have hright : IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc' p₂) f₂ := by
    dsimp only [floc']
    rwa [withSphericalFactors_of_mem Ω floc a (hΩ C.right_mem)]
  obtain ⟨hfD, hfG, htrD, htrG, heq, hcuspidal⟩ := hM S hCS fInf floc' f₁ f₂ hleft hright
  have hlocalD (p : P) (hp : p ∈ Ω) : DTest floc' p = DTest floc p := by
    by_cases hp₁ : p = p₁
    · simp only [divisionLocalTests, withDistinguishedFactors, hp₁, dite_true]
    by_cases hp₂ : p = p₂
    · simp only [divisionLocalTests, withDistinguishedFactors, hp₂, dite_true]
    simp only [divisionLocalTests, withDistinguishedFactors, hp₁, hp₂, dite_false, floc']
    rw [withSphericalFactors_of_mem Ω floc a hp]
  have hlocalG (p : P) (hp : p ∈ Ω) :
      generalLinearLocalTests floc' p = generalLinearLocalTests floc p := by
    exact congrArg (fun f : SchwartzBruhat (Mₚ p) =>
      TestFunction.pullback (localGLHomeomorph E (r + 1) (.inr p)).toHomeomorph f)
      (withSphericalFactors_of_mem Ω floc a hp)
  let aD (p : W) := (DC p).pullback (C.compact p) (a p)
  let aG (p : W) := (GC p).pullback (hUG p) (a p)
  have haD (p : W) :
      DTest floc' p = Character.cornerTest _ _ (C.compact p) (aD p) := by
    simp only [divisionLocalTests, withDistinguishedFactors,
      C.ne_left_of_notMem (outside p), C.ne_right_of_notMem (outside p), dite_false, floc']
    rw [withSphericalFactors_of_notMem Ω floc a p]
    exact C.pullback_sphericalMatrixTest t₁ t₂ ν₁ ν₂ p (outside p) (a p)
  have haG (p : W) :
      generalLinearLocalTests floc' p = Character.cornerTest _ _ (hUG p) (aG p) := by
    refine (congrArg (fun f : SchwartzBruhat (Mₚ p) =>
      TestFunction.pullback (localGLHomeomorph E (r + 1) (.inr p)).toHomeomorph f)
      (withSphericalFactors_of_notMem Ω floc a p)).trans ?_
    exact pullback_sphericalMatrixTest_generalLinear (a p)
  have hsd := hasSum_restrictedSpectralWeights_full Dfac hQ Ω T
    (fun p hp => (DC ⟨p, hp⟩).measure_subgroup)
    (fun i p hp => (DC ⟨p, hp⟩).finrank_fixedVectors_le_one (C.compact p)
      ((Dfac i).ρ p) ((Dfac i).admissible p) ((Dfac i).irreducible p))
    Dinf (integrable_archimedeanKernel_pullback eD fInf)
    (fun i => (Dfac i).infiniteOperator_isTraceClass_of_chart eD hArch fInf)
    (DTest floc) (DTest floc') hlocalD aD (fun p _ => haD p) hfD htrD
  have hsg := hasSum_restrictedSpectralWeights_of_range Gfac Cusp hRD hR Ω T
    (fun p hp => (GC ⟨p, hp⟩).measure_subgroup)
    (fun j p hp => (GC ⟨p, hp⟩).finrank_fixedVectors_le_one (hUG p)
      ((Gfac j).ρ p) ((Gfac j).admissible p) ((Gfac j).irreducible p))
    Ginf (integrable_archimedeanKernel_pullback eG fInf)
    (fun j => (Gfac j).infiniteOperator_isTraceClass_of_chart eG hArch fInf)
    (generalLinearLocalTests floc) (generalLinearLocalTests floc') hlocalG aG
    (fun p _ => haG p) hfG htrG hcuspidal
  refine ⟨_, hsd, ?_⟩
  rw [heq]
  exact (hsg.mul_left (C.scale : ℂ)).congr_fun fun j => mul_assoc _ _ _

/-- The matching trace identity persists after restricting both spectra to the
spherical Hecke class of any fixed summand of the split cuspidal spectrum. -/
theorem hasSum_matchingCuspidalSpectra_in_sphericalClass (j₀ : GFixed) :
    ∃ s : ℂ,
      HasSum (fun i : DClass j₀ => weightD i.1) s ∧
      HasSum (fun j : GClass j₀ => weightG j.1) s := by
  have hsum := hasSum_matchingCuspidalSphericalSpectra C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ fInf floc
    f₁ f₂ hQ hRD hR hArch hM h₁ h₂
  obtain ⟨_, ha, hb⟩ := hsum ∅ (fun _ => 1)
  refine @hasSum_fibre_eq_of_hasSum_eq DFixed GFixed W (fun p => Hₚ p)
    (fun p => sphericalHeckeSemiring (r := r) p.1)
    (fun p => sphericalHeckeAlgebra (r := r) p.1)
    χD χG weightD weightG ?_ ?_ ?_ ?_ hsum j₀
  · simpa only [Finset.prod_empty, mul_one] using ha.summable
  · simpa only [Finset.prod_empty, mul_one] using hb.summable
  · intro p a
    exact ⟨_, fun i => (Dfac i).norm_sphericalCharacter_le (i.2 p p.2) (DC p) a,
      fun j => (Gfac j).norm_sphericalCharacter_le (j.2 p p.2) (GC p) a⟩
  · intro p a
    exact ⟨star a, fun i => (Dfac i).sphericalCharacter_star (i.2 p p.2) (DC p) a,
      fun j => (Gfac j).sphericalCharacter_star (j.2 p p.2) (GC p) a⟩

/-- When the `GL` spherical class consists of one summand, the division-side
spectral sum over the matching class equals the contribution of that summand. -/
theorem hasSum_matchingCuspidalSpectra_single (j₀ : GFixed)
    (hunique : ∀ j : GClass j₀, j.1 = j₀) :
    HasSum (fun i : DClass j₀ => weightD i.1) (weightG j₀) := by
  obtain ⟨s, hd, hg⟩ := hasSum_matchingCuspidalSpectra_in_sphericalClass C t₁ t₂ ν₁ ν₂
    Dfac Gfac Ω hΩ fInf floc f₁ f₂ hQ hRD hR hArch hM h₁ h₂ j₀
  let j₁ : GClass j₀ := ⟨j₀, fun _ => rfl⟩
  let : Unique (GClass j₀) := ⟨⟨j₁⟩, fun j => Subtype.ext (hunique j)⟩
  have huniv : (Finset.univ : Finset (GClass j₀)) = {j₁} := by
    ext j
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subtype.ext (hunique j)))
  have hsingle : HasSum (fun j : GClass j₀ => weightG j.1) (weightG j₀) := by
    simpa only [huniv, Finset.sum_singleton] using
      hasSum_fintype (fun j : GClass j₀ => weightG j.1)
  exact hg.unique hsingle ▸ hd

set_option hygiene false in
local notation "σD" => fun i => (Dfac i).chartedInfiniteRepresentation eD
set_option hygiene false in
local notation "σG" => fun j => (Gfac j).chartedInfiniteRepresentation eG
set_option hygiene false in
local notation "DInfinite" => fun j₀ : GFixed =>
  {i : DClass j₀ // UnitarilyEquivalent (σD i.1.1) (σG j₀.1)}
set_option hygiene false in
local notation "finiteD" => fun i => ((Dfac i).scale : ℂ) *
  ∏ p ∈ Ω, Character.distribution (μD p) ((Dfac i).ρ p) ((Dfac i).admissible p) (DTest floc p)
set_option hygiene false in
local notation "finiteG" => fun j => (C.scale : ℂ) * ((Gfac j).scale : ℂ) *
  ∏ p ∈ Ω, Character.distribution (localHaar E r p) ((Gfac j).ρ p)
    ((Gfac j).admissible p) (generalLinearLocalTests floc p)

/-- In the common spherical class, the archimedean character of the selected `GL`
summand isolates a sum over the division summands with equivalent infinite factor.
The coefficients of the resulting identity involve only the finite tests. -/
theorem hasSum_matchingCuspidalSpectra_in_infiniteClass
    (hsep : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (j₀ : GFixed) (hunique : ∀ j : GClass j₀, j.1 = j₀) :
    HasSum (fun i : DInfinite j₀ => finiteD i.1.1.1) (finiteG j₀.1) := by
  let AD (i : DClass j₀) (f : ArchimedeanGL.SmoothCompactKernel E (r + 1)) :=
    (Dfac i.1.1).infiniteOperator (fun x => f.1.1 (eD x))
      (integrable_archimedeanKernel_pullback eD f)
  let AG (f : ArchimedeanGL.SmoothCompactKernel E (r + 1)) :=
    (Gfac j₀.1).infiniteOperator (fun x => f.1.1 (eG x)) (integrable_archimedeanKernel_pullback eG f)
  refine (hsep E (r + 1) (ArchimedeanGL.leftHaarMeasure E (r + 1))
    (DClass j₀) (fun i => (Dfac i.1.1).H) (fun i => σD i.1.1) AD
    (Gfac j₀.1).H (σG j₀.1) AG (fun i => finiteD i.1.1) (finiteG j₀.1)
    (fun i => (Dfac i.1.1).chartedInfiniteRepresentation_irreducible eD)
    (fun i f => (Dfac i.1.1).isIntegratedOperator_charted eD f)
    ((Gfac j₀.1).chartedInfiniteRepresentation_irreducible eG)
    (fun f => (Gfac j₀.1).isIntegratedOperator_charted eG f) ?_).1
  intro f
  have hsum := hasSum_matchingCuspidalSpectra_single C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ f floc
    f₁ f₂ hQ hRD hR hArch hM h₁ h₂ j₀ hunique
  have hg : (C.scale : ℂ) * (Gfac j₀.1).spectralWeight Ω (fun x => f.1.1 (eG x))
      (integrable_archimedeanKernel_pullback eG f) (generalLinearLocalTests floc) =
      finiteG j₀.1 * operatorTrace (AG f) := by
    simp only [RestrictedTraceSummand.spectralWeight, AG]
    ac_rfl
  rw [← hg]
  refine hsum.congr_fun fun i => ?_
  simp only [RestrictedTraceSummand.spectralWeight, AD]
  ac_rfl

end

end Langlands.TraceFormula
