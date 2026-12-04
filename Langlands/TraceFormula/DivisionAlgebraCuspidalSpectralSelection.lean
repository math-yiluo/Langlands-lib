import Langlands.TraceFormula.DivisionAlgebraCuspidalFiniteMatching
import Langlands.TraceFormula.DivisionAlgebraCuspidalSphericalSpectra
import Langlands.TraceFormula.ChartedSupercuspidalMatching
import Langlands.JacquetLanglands.DivisionRegularOpen
import Langlands.TraceFormula.FiniteProductSeparation

/-! # One division summand selected by the finite local characters -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2400
set_option maxHeartbeats 5100000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Langlands.TraceFormula

open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis (Distribution SchwartzBruhat)
open Langlands.Hecke
open scoped Classical
open FiniteAlgebraUnits.PlaceChart (placeChart)
open ArchimedeanUnitary

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance cuspidalSelectionGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalSelectionGeneralLinearSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "Place" => Langlands.Global.FinitePlace E
set_option hygiene false in
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Dₚ" => fun p : Place => PlaceGroupPoints E D (Sum.inr p)
local notation "GLₚ" => fun p : Place => PlaceGroupPoints E GLₙ (Sum.inr p)

local instance cuspidalSelectionDivisionTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (Dₚ p) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

local instance cuspidalSelectionGeneralLinearTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (GLₚ p) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

local instance cuspidalSelectionDivisionSecondCountable (p : Place) :
    SecondCountableTopology (Dₚ p) := by
  let : SecondCountableTopology (FiniteCompletion E p) := finiteCompletion_secondCountableTopology E p
  exact (D).affinePointsSecondCountableTopology (placeCompletion E (.inr p))

section Separation

variable (p : Place) {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion E p) Δ]
  [FiniteDimensional (FiniteCompletion E p) Δ] [Algebra.IsCentral (FiniteCompletion E p) Δ]
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion E p) Δ] [IsTopologicalRing Δ]

private theorem isSeparatingOn_divisionChart
    (t : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p] Δ)
    (mu : Measure (Dₚ p)) [mu.IsHaarMeasure] :
    IsSeparatingOn (irreducibleDistributions.{0, 0} mu)
      {f : SchwartzBruhat (Dₚ p) | Function.support (f : Dₚ p → ℂ) ⊆
        (placeChart A p t) ⁻¹' {x | IsRegular (FiniteCompletion E p) Δ x}} := by
  let : ValuativeRel (FiniteCompletion E p) := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E p) :=
    (CompletionPadic.topologicalData p).localField
  let : CharZero (FiniteCompletion E p) := Algebra.charZero_of_charZero E _
  let : CompactSpace (LeftQuotient (Subgroup.center Δˣ)) :=
    compactSpace_leftQuotient_divisionUnits (FiniteCompletion E p) Δ _ le_rfl
  let e := placeChart A p t
  let : CompactSpace (LeftQuotient (Subgroup.center (Dₚ p))) := compactCentralQuotient_of_equiv e
  let : mu.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact isSeparatingOn_irreducibleDistributions_of_dense mu
    ((isOpen_regularDivisionUnits (FiniteCompletion E p) Δ).preimage e.continuous)
    ((dense_regularDivisionUnits (FiniteCompletion E p) Δ).preimage e.toHomeomorph.isOpenMap)

end Separation

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance cuspidalSelectionLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance cuspidalSelectionRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance cuspidalSelectionLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance cuspidalSelectionRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (C : DivisionAlgebraTraceData A r p₁ p₂)
  (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ)
  [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]

set_option hygiene false in
local notation "μD" => C.divisionTraceHaar t₁ t₂ ν₁ ν₂
set_option hygiene false in
local notation "Allowed" => fun p : Place =>
  {f : SchwartzBruhat (Dₚ p) | Function.support (f : Dₚ p → ℂ) ⊆ divisionTestLocus t₁ t₂ p}

local instance cuspidalSelectionDivisionHaarRegular (p : Place) : (μD p).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- The irreducible characters of the local division-side group at a finite place are
separated by the allowed tests: tests in the division chart at the two division places and
all tests at the split places. -/
theorem isSeparatingOn_allowed (hne : p₁ ≠ p₂) (p : Place) :
    IsSeparatingOn (irreducibleDistributions.{0, 0} (μD p)) (Allowed p) := by
  dsimp only
  by_cases h₁ : p = p₁
  · subst p
    rw [divisionTestLocus_left]
    exact isSeparatingOn_divisionChart p₁ t₁ _
  by_cases h₂ : p = p₂
  · subst p
    rw [divisionTestLocus_right t₁ t₂ hne]
    exact isSeparatingOn_divisionChart p₂ t₂ _
  rw [divisionTestLocus_split t₁ t₂ h₁ h₂]
  simpa only [Set.subset_univ, Set.ofPred_true] using
    isSeparatingOn_irreducibleDistributions.{0, 0} (μD p)

set_option hygiene false in
local notation "eD" => finiteAlgebraInfiniteChart A C.infinite
set_option hygiene false in
local notation "eG" => GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)
set_option hygiene false in
local notation "L2D" => Lp ℂ 2 (canonicalMeasure E D)
set_option hygiene false in
local notation "L2G" => Lp ℂ 2 (canonicalMeasure E GLₙ)

variable {hPD : ParabolicDynamicStatement.{0}} {hD : IsConnectedReductive D} {hG : IsConnectedReductive GLₙ}
  {I J : Type} {Q : I → Submodule ℂ L2D} {R : J → Submodule ℂ L2G}
  [∀ i, CompleteSpace (Q i)] [∀ j, CompleteSpace (R j)]
  (Dfac : ∀ i, RestrictedTraceSummand hD C.level C.compact μD (archimedeanChartHaar eD) (Q i))
  (Gfac : ∀ j, RestrictedTraceSummand hG (integralOpenSubgroup E r)
    (isCompact_integralOpenSubgroup E r) (localHaar E r) (archimedeanChartHaar eG) (R j))
  (Ω : Finset Place) (hΩ : C.exceptional ⊆ Ω)

set_option hygiene false in
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG

local instance cuspidalSelectionCuspidalComplete : CompleteSpace (Cusp) :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG).completeSpace_coe

variable [∀ j, CompleteSpace (Submodule.comap (Cusp).subtype (R j))]

local instance cuspidalSelectionValuativeRel (p : Place) : ValuativeRel (FiniteCompletion E p) :=
  (CompletionPadic.topologicalData p).valuativeRel
local instance cuspidalSelectionLocalField (p : Place) :
    IsNonarchimedeanLocalField (FiniteCompletion E p) :=
  (CompletionPadic.topologicalData p).localField

set_option hygiene false in
local notation "W" => {p : Place // p ∉ Ω}
set_option hygiene false in
local notation "DFixed" => {i : I // (Dfac i).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "GFixed" => {j : J // (Gfac j).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "χD" => fun (i : DFixed) (p : W) => (Dfac i).sphericalCharacter (i.2 p p.2)
  (C.sphericalChart t₁ t₂ ν₁ ν₂ p (fun hp => p.2 (hΩ hp)))
set_option hygiene false in
local notation "χG" => fun (j : GFixed) (p : W) => (Gfac j).sphericalCharacter (j.2 p p.2)
  (SphericalTraceChart.ofGeneralLinear E r p)
set_option hygiene false in
local notation "DClass" => fun j₀ : GFixed => {i : DFixed // ∀ p : W, χD i p = χG j₀ p}
set_option hygiene false in
local notation "GClass" => fun j₀ : GFixed => {j : GFixed // ∀ p : W, χG j p = χG j₀ p}
set_option hygiene false in
local notation "DInfinite" => fun j₀ : GFixed => {i : DClass j₀ // UnitarilyEquivalent
  ((Dfac i.1.1).chartedInfiniteRepresentation eD) ((Gfac j₀.1).chartedInfiniteRepresentation eG)}
set_option hygiene false in
local notation "B" => fun p : Place => SmoothRep.of ((Gfac j₀.1).ρ p) ((Gfac j₀.1).admissible p).1

include Dfac in
omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂] in
/-- The local characters of the summands of the division family are irreducible
distributions. -/
theorem divisionCharacter_mem (i : I) (p : Place) :
    Character.distribution (μD p) ((Dfac i).ρ p) ((Dfac i).admissible p) ∈
      irreducibleDistributions.{0, 0} (μD p) :=
  distribution_mem_irreducibleDistributions (μD p) ((Dfac i).ρ p)
    ((Dfac i).admissible p) ((Dfac i).irreducible p)

set_option hygiene false in
local notation "Mₚ" => fun p : Place => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)
set_option hygiene false in
local notation "Ω'" => Ω \ {p₁}
set_option hygiene false in
local notation "traceG" => fun (p : Place) =>
  Character.distribution (localHaar E r p) ((Gfac j₀.1).ρ p) ((Gfac j₀.1).admissible p)
set_option hygiene false in
local notation "traceD" => fun (i : DInfinite j₀) (p : Place) =>
  Character.distribution (μD p) ((Dfac i.1.1.1).ρ p) ((Dfac i.1.1.1).admissible p)
set_option hygiene false in
local notation "splitTest" => fun a₁ : SchwartzBruhat (Mₚ p₁) =>
  TestFunction.pullback (matrixTraceChart (r := r) p₁).toHomeomorph a₁
set_option hygiene false in
local notation "leftTest" => fun f₁ : SchwartzBruhat Δ₁ˣ =>
  TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁
set_option hygiene false in
local notation "baseG" => ((C.scale : ℂ) * ((Gfac j₀.1).scale : ℂ))
set_option hygiene false in
local notation "baseD" => fun (i : DInfinite j₀) => ((Dfac i.1.1.1).scale : ℂ)
set_option hygiene false in
local notation "target" => matchingLocalRepresentation C t₁ t₂ B B₁ B₂

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂] in
/-- Outside the displayed set, the common spherical characters give equivalent
local representations through the split chart. -/
theorem nonempty_equiv_matchingOutside (j₀ : GFixed) (i : DInfinite j₀)
    (B₁ : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ) (B₂ : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ)
    (p : Place) (hp : p ∉ Ω) :
    Nonempty (((Dfac i.1.1.1).ρ p).Equiv (target p).representation) := by
  let : TopologicalSpace (FiniteLocalGL E (r + 1) p) := canonicalTopology E r p
  let q : W := ⟨p, hp⟩
  let hbad : p ∉ C.exceptional := fun h => hp (hΩ h)
  let h₁ := C.ne_left_of_notMem hbad
  let h₂ := C.ne_right_of_notMem hbad
  let cD := C.sphericalChart t₁ t₂ ν₁ ν₂ p hbad
  let cG := SphericalTraceChart.ofGeneralLinear E r p
  let a := Dfac i.1.1.1
  let b := Gfac j₀.1
  have hd := i.1.1.2 p hp
  have hg := j₀.2 p hp
  have hχ : a.sphericalCharacter hd cD = b.sphericalCharacter hg cG := i.1.2 q
  obtain ⟨e⟩ := cD.nonempty_equiv_of_sphericalCharacters (C.compact p) cG
    (isCompact_integralOpenSubgroup E r p) (a.ρ p) (b.ρ p)
    (a.admissible p) (b.admissible p) (a.irreducible p) (b.irreducible p) hd hg
    (a.character p hd) (b.character p hg) (a.character_on_factor p hd)
    (b.character_on_factor p hg) hχ
  have hD₀ : ((a.ρ p).comp cD.chart.symm.toMonoidHom).comp cD.chart.toMonoidHom = a.ρ p := by
    apply MonoidHom.ext
    intro g
    change a.ρ p (cD.chart.symm (cD.chart g)) = a.ρ p g
    rw [cD.chart.symm_apply_apply]
  have hG₀ : ((b.ρ p).comp cG.chart.symm.toMonoidHom).comp cD.chart.toMonoidHom =
      (b.ρ p).comp (splitLocalTraceChart p (C.split p h₁ h₂)).toMonoidHom := rfl
  have h' : Nonempty (Representation.Equiv
      (((a.ρ p).comp cD.chart.symm.toMonoidHom).comp cD.chart.toMonoidHom)
      (((b.ρ p).comp cG.chart.symm.toMonoidHom).comp cD.chart.toMonoidHom)) :=
    ⟨CuspidalSupport.equivComp e cD.chart.toMonoidHom⟩
  rw [hD₀, hG₀] at h'
  rw [matchingLocalRepresentation_split C t₁ t₂ B B₁ B₂ h₁ h₂]
  exact h'

section Common

variable (hQ : IsHilbertSum ℂ (fun i => Q i) (fun i => (Q i).subtypeₗᵢ))
  (hRD : ∀ j, R j ≤ Cusp)
  (hR : IsHilbertSum ℂ (fun j => Submodule.comap (Cusp).subtype (R j))
    (fun j => (Submodule.comap (Cusp).subtype (R j)).subtypeₗᵢ))
  (hArch : ArchimedeanUnitaryTraceClassStatement.{0, 0})
  (hM : C.HasCuspidalMatchingTraces A hPD hD hG t₁ t₂ (matrixTraceHaar E r p₁) ν₁
    (matrixTraceHaar E r p₂) ν₂)
  (hsep : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
  (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0})
  (j₀ : GFixed) (hunique : ∀ j : GClass j₀, j.1 = j₀)
  (hne : p₁ ≠ p₂) (hd₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = (r + 1) ^ 2)
  (B₁ : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ) (B₂ : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ)
  (hr : completionJacquetLanglandsPair p₂ (r + 1) Δ₂
    (ModuleCat.of ℂ ((Gfac j₀.1).V p₂)) (ModuleCat.of ℂ B₂)
    (((Gfac j₀.1).ρ p₂).comp (matrixTraceChart (r := r) p₂).symm.toMonoidHom) B₂.representation)

include hQ hRD hR hArch hM hsep hLc hunique hne hd₂ hr in
/-- For a cuspidal matching test pair at the first division place and arbitrary local tests
at the other places, regular at the second division place, the weighted products of the local
characters of the division summands in the common class sum to the split coefficient times
the product of the characters of the matching local representations. -/
theorem hasSum_cuspidalMatchingFiniteProducts
    (hAdm : ∀ p, (target p).IsAdmissible)
    (a₁ : SchwartzBruhat (Mₚ p₁)) (f₁ : SchwartzBruhat Δ₁ˣ)
    (hm₁ : IsCuspidalMatchingTestPair (matrixTraceHaar E r p₁) ν₁ a₁ f₁)
    (g : ∀ p : Place, SchwartzBruhat (Dₚ p))
    (hg₂ : Function.support (g p₂ : Dₚ p₂ → ℂ) ⊆ divisionTestLocus t₁ t₂ p₂) :
    HasSum (fun i : DInfinite j₀ => (baseD i * traceD i p₁ (leftTest f₁)) *
      ∏ p ∈ Ω', traceD i p (g p))
      ((baseG * traceG p₁ (splitTest a₁) * (-1 : ℂ) ^ r) *
        ∏ p ∈ Ω', Character.distribution (μD p) (target p).representation (hAdm p) (g p)) := by
  have h₁Ω := hΩ C.left_mem
  have h₂Ω := hΩ C.right_mem
  have h₁Ω' : p₁ ∉ Ω' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
  have h₂Ω' : p₂ ∈ Ω' := Finset.mem_sdiff.mpr
    ⟨h₂Ω, fun h => hne.symm (Finset.mem_singleton.mp h)⟩
  obtain ⟨floc, f₂, hleft, hm₂, htests⟩ := exists_cuspidalMatchingFiniteTests C t₁ t₂ ν₂
    hne hd₂ a₁ f₁ g hg₂
  have hm₁' : IsCuspidalMatchingTestPair (matrixTraceHaar E r p₁) ν₁ (floc p₁) f₁ :=
    hleft.symm ▸ hm₁
  let fD := divisionLocalTests A C.split floc (leftTest f₁)
    (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂)
  have hleftD : fD p₁ = leftTest f₁ := withDistinguishedFactors_left _ _ _
  have hleftG : generalLinearLocalTests floc p₁ = splitTest a₁ := by
    change TestFunction.pullback (matrixTraceChart (r := r) p₁).toHomeomorph (floc p₁) = _
    rw [hleft]
  have hmatch := hasSum_matchingCuspidalSpectra_in_infiniteClass C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ
    floc f₁ f₂ hQ hRD hR hArch hM hm₁' hm₂ hsep j₀ hunique
  have hreg := prod_distribution_eq_sign_away_cuspidalPlace C t₁ t₂ ν₁ ν₂ B B₁ B₂
    hLc hne hd₂ (Gfac j₀.1).admissible hAdm hr Ω' h₁Ω' h₂Ω' floc f₁ f₂ hm₂
  change (∏ p ∈ Ω', traceG p (generalLinearLocalTests floc p)) =
    (-1 : ℂ) ^ r * ∏ p ∈ Ω', Character.distribution (μD p) (target p).representation (hAdm p) (fD p) at hreg
  have hprodD (f : (p : Place) → Distribution (Dₚ p)) :
      (∏ p ∈ Ω', f p (fD p)) = ∏ p ∈ Ω', f p (g p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ≠ p₁ := fun h => h₁Ω' (h ▸ hp)
    exact congrArg (f p) (htests p hnot)
  rw [hprodD] at hreg
  change HasSum (fun i : DInfinite j₀ => baseD i * ∏ p ∈ Ω, traceD i p (fD p))
    (baseG * ∏ p ∈ Ω, traceG p (generalLinearLocalTests floc p)) at hmatch
  have hcoef : (baseG * ∏ p ∈ Ω, traceG p (generalLinearLocalTests floc p)) =
      (baseG * traceG p₁ (splitTest a₁) * (-1 : ℂ) ^ r) *
        ∏ p ∈ Ω', Character.distribution (μD p) (target p).representation (hAdm p) (g p) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₁Ω, hleftG, hreg]
    ring
  rw [hcoef] at hmatch
  refine hmatch.congr_fun fun i => ?_
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₁Ω, hleftD,
    hprodD (fun p => traceD i p), mul_assoc]

include hQ hRD hR hArch hM hsep hLc hunique hne hd₂ hr in
/-- Within the common spherical Hecke class and common archimedean class, the coefficients of
the division summands whose local characters at the places of `Ω \ {p₁}` are those of the
matching local representations sum to the split coefficient. -/
theorem sum_filter_cuspidalMatchingCoefficients_eq [Fintype (DInfinite j₀)]
    (hAdm : ∀ p, (target p).IsAdmissible) (hIrr : ∀ p, (target p).IsIrreducible)
    (a₁ : SchwartzBruhat (Mₚ p₁)) (f₁ : SchwartzBruhat Δ₁ˣ)
    (hm₁ : IsCuspidalMatchingTestPair (matrixTraceHaar E r p₁) ν₁ a₁ f₁) :
    ∑ i ∈ Finset.univ with ∀ p ∈ Ω', traceD i p =
        Character.distribution (μD p) (target p).representation (hAdm p),
      baseD i * traceD i p₁ (leftTest f₁) =
      baseG * traceG p₁ (splitTest a₁) * (-1 : ℂ) ^ r := by
  let c (i : DInfinite j₀) : ℂ := baseD i * traceD i p₁ (leftTest f₁)
  let c₀ : ℂ := baseG * traceG p₁ (splitTest a₁) * (-1 : ℂ) ^ r
  let charD (i : DInfinite j₀) (p : Place) : Distribution (Dₚ p) := traceD i p
  let char₀ (p : Place) : Distribution (Dₚ p) :=
    Character.distribution (μD p) (target p).representation (hAdm p)
  have hSep (p : Place) (_hp : p ∈ Ω') :
      IsSeparatingOn (insert (char₀ p) (Set.range fun i => charD i p)) (Allowed p) := by
    have h₀ : char₀ p ∈ irreducibleDistributions.{0, 0} (μD p) :=
      distribution_mem_irreducibleDistributions (μD p) (target p).representation (hAdm p) (hIrr p)
    have hfamily (i : DInfinite j₀) : charD i p ∈ irreducibleDistributions.{0, 0} (μD p) :=
      divisionCharacter_mem C t₁ t₂ ν₁ ν₂ Dfac i.1.1.1 p
    have hRange : (Set.range fun i : DInfinite j₀ => charD i p) ⊆
        irreducibleDistributions.{0, 0} (μD p) :=
      (Set.range_subset_iff (f := fun i : DInfinite j₀ => charD i p)
        (s := irreducibleDistributions.{0, 0} (μD p))).mpr hfamily
    exact (isSeparatingOn_allowed C t₁ t₂ ν₁ ν₂ hne p).mono (Set.insert_subset h₀ hRange)
  have h₂Ω' : p₂ ∈ Ω' := Finset.mem_sdiff.mpr
    ⟨hΩ C.right_mem, fun h => hne.symm (Finset.mem_singleton.mp h)⟩
  have hProd (g : ∀ p : Place, SchwartzBruhat (Dₚ p)) (hg : ∀ p ∈ Ω', g p ∈ Allowed p) :
      ∑ i : DInfinite j₀, c i * ∏ p ∈ Ω', charD i p (g p) = c₀ * ∏ p ∈ Ω', char₀ p (g p) :=
    (hasSum_fintype _).unique (hasSum_cuspidalMatchingFiniteProducts C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ
      hQ hRD hR hArch hM hsep hLc j₀ hunique hne hd₂ B₁ B₂ hr hAdm a₁ f₁ hm₁ g (hg p₂ h₂Ω'))
  exact sum_filter_eq_of_product_identity charD char₀ Allowed Ω' hSep Finset.univ c c₀ hProd

include hQ hRD hR hArch hM hsep hLc hunique hne hd₂ hr in
/-- Within the common spherical Hecke class and common archimedean class, one
summand has all the matching local components at the displayed finite places. -/
theorem exists_matchingCuspidalFiniteSpectra [Finite (DInfinite j₀)]
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{0, 0, 0})
    (hl : completionJacquetLanglandsPair p₁ (r + 1) Δ₁
      (ModuleCat.of ℂ ((Gfac j₀.1).V p₁)) (ModuleCat.of ℂ B₁)
      (((Gfac j₀.1).ρ p₁).comp (matrixTraceChart (r := r) p₁).symm.toMonoidHom) B₁.representation)
    (hsq : IsSquareIntegrable (((Gfac j₀.1).ρ p₁).comp (matrixTraceChart (r := r) p₁).symm.toMonoidHom))
    (hsc : GeneralLinear.IsSupercuspidal
      (((Gfac j₀.1).ρ p₁).comp (matrixTraceChart (r := r) p₁).symm.toMonoidHom))
    (hAdm₁ : B₁.IsAdmissible) (hAdm₂ : B₂.IsAdmissible)
    (hIrr₁ : B₁.IsIrreducible) (hIrr₂ : B₂.IsIrreducible) :
    ∃ i : DInfinite j₀, ∀ p, Nonempty (((Dfac i.1.1.1).ρ p).Equiv (target p).representation) := by
  classical
  let : Fintype (DInfinite j₀) := Fintype.ofFinite _
  let Dloc (i : DInfinite j₀) := SmoothRep.of ((Dfac i.1.1.1).ρ p₁) ((Dfac i.1.1.1).admissible p₁).1
  obtain ⟨a₁, f₁, hm₁, htr₁, hs₁⟩ := exists_chartedSupercuspidalMatchingSelection p₁ hLM t₁
    (μD p₁) ν₁ (C.measurePreserving_divisionTraceHaar_left t₁ t₂ ν₁ ν₂)
    (B p₁) ((Gfac j₀.1).admissible p₁) B₁ hl hsq hsc Dloc
    (fun i => (Dfac i.1.1.1).admissible p₁) (fun i => (Dfac i.1.1.1).irreducible p₁)
  have hAdm := matchingLocalRepresentation_isAdmissible C t₁ t₂ B B₁ B₂ hne
    (Gfac j₀.1).admissible hAdm₁ hAdm₂
  have hIrr := matchingLocalRepresentation_isIrreducible C t₁ t₂ B B₁ B₂ hne
    (Gfac j₀.1).irreducible hIrr₁ hIrr₂
  have hcoeff := sum_filter_cuspidalMatchingCoefficients_eq C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ
    hQ hRD hR hArch hM hsep hLc j₀ hunique hne hd₂ B₁ B₂ hr hAdm hIrr a₁ f₁ hm₁
  have hscale : baseG * traceG p₁ (splitTest a₁) * (-1 : ℂ) ^ r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr C.scale_pos.ne')
      (Complex.ofReal_ne_zero.mpr (Gfac j₀.1).scale_pos.ne')) htr₁) (by simp)
  obtain ⟨i, hi, hic⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcoeff.trans_ne hscale)
  refine ⟨i, fun p => ?_⟩
  by_cases hp : p ∈ Ω
  · by_cases h : p = p₁
    · subst p
      rw [matchingLocalRepresentation_left]
      exact hs₁ i (right_ne_zero_of_mul hic)
    have hp' : p ∈ Ω' := Finset.mem_sdiff.mpr ⟨hp, fun hh => h (Finset.mem_singleton.mp hh)⟩
    exact CharacterSeparation.nonempty_equiv_of_distribution_eq (μD p)
      ((Dfac i.1.1.1).admissible p) (hAdm p) ((Dfac i.1.1.1).irreducible p) (hIrr p)
      ((Finset.mem_filter.mp hi).2 p hp')
  · exact nonempty_equiv_matchingOutside C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ j₀ i B₁ B₂ p hp

end Common

end Langlands.TraceFormula
