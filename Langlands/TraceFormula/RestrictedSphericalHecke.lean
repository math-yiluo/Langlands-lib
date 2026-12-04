import Langlands.TraceFormula.RestrictedSpectralExpansion
import Langlands.TraceFormula.ChartedCornerTrace
import Langlands.Automorphic.GeneralLinearLocalChart
import Langlands.Representation.Unramified.SphericalHeckeCommutativity

/-! # Spherical Hecke characters of restricted spectral summands -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Automorphic Langlands.Automorphic.GeneralLinearLocalChart

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {p : Langlands.Global.FinitePlace F}

local notation "MatrixGL" => FiniteLocalGL F (r + 1) p
local notation "K₀" => Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r
local notation "hK₀" => Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r
local notation "ν₀" => Unramified.sphericalHaar (CompletionPadic.padicField p) r
local notation "H₀" => Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r

local instance : TopologicalSpace MatrixGL := canonicalTopology F r p
local instance : IsTopologicalGroup MatrixGL :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance : MeasurableSpace MatrixGL := borel _
local instance : BorelSpace MatrixGL := ⟨rfl⟩
local instance : (ν₀).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

section Local

variable {M : Type} [Group M] [TopologicalSpace M] [MeasurableSpace M]

/-- A local group chart identifying the subgroup and its measure with the standard
spherical subgroup and Haar measure of `GL_{r+1}(F_p)`. -/
structure SphericalTraceChart (p : Langlands.Global.FinitePlace F) (r : ℕ)
    (μG : Measure M) (U : OpenSubgroup M) where
  chart : M ≃ₜ* FiniteLocalGL F (r + 1) p
  measurePreserving : MeasurePreserving chart μG
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
  mem_iff (g : M) : g ∈ U ↔
    chart g ∈ Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r

namespace SphericalTraceChart

variable [IsTopologicalGroup M] [BorelSpace M]
  {μG : Measure M} [μG.IsHaarMeasure] {U : OpenSubgroup M}
  (C : SphericalTraceChart p r μG U) (hU : IsCompact (U : Set M))

/-- Transport a spherical Hecke element to the corner of the local group. -/
def pullback : H₀ →ₐ[ℂ] HeckeAlgebra.Corner μG U hU :=
  (cornerCoordinateEquiv C.chart μG ν₀ U K₀ hU hK₀ (fun g => (C.mem_iff g).symm)
    C.measurePreserving).toAlgHom

@[simp]
theorem pullback_apply (a : H₀) (x : M) :
    C.pullback hU a x = a (C.chart x) := rfl

theorem pullback_star (a : H₀) : C.pullback hU (star a) = star (C.pullback hU a) :=
  cornerCoordinateEquiv_star C.chart μG ν₀ U K₀ hU hK₀ (fun g => (C.mem_iff g).symm)
    C.measurePreserving a

theorem integral_norm_pullback (a : H₀) :
    (∫ x, ‖C.pullback hU a x‖ ∂μG) = ∫ y, ‖a y‖ ∂ν₀ :=
  integral_norm_cornerCoordinateEquiv C.chart μG ν₀ U K₀ hU hK₀ (fun g => (C.mem_iff g).symm)
    C.measurePreserving a

omit [IsTopologicalGroup M] [BorelSpace M] [μG.IsHaarMeasure] in
include C in
theorem measure_subgroup : μG (U : Set M) = 1 := by
  have hpre : C.chart ⁻¹' (K₀ : Set MatrixGL) = (U : Set M) :=
    Set.ext fun x => (C.mem_iff x).symm
  rw [← hpre, C.measurePreserving.measure_preimage
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r).isOpen.measurableSet.nullMeasurableSet]
  exact Unramified.sphericalHaar_self (CompletionPadic.padicField p) r

include C hU in
theorem finrank_fixedVectors_le_one {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors ρ U.toSubgroup) ≤ 1 :=
  finrank_fixedVectors_le_one_of_chart C.chart μG ν₀ C.measurePreserving U hU K₀ hK₀
    C.mem_iff ρ hρ hi (Unramified.sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField p) r)

theorem hasSphericalHeckeCharacterOn {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} {W : Submodule ℂ V} {χ : HeckeAlgebra.Corner μG U hU →ₐ[ℂ] ℂ}
    (hχ : HasCornerCharacterOn μG U hU ρ W χ) :
    DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn
      (ρ.comp C.chart.symm.toMonoidHom) W (χ.comp (C.pullback hU)) :=
  HasCornerCharacterOn.comp_symm C.chart μG ν₀ C.measurePreserving U hU K₀ hK₀ C.mem_iff hχ

/-- The spherical characters determine the two representations in their common matrix
chart when both compact-open fixed spaces are lines. -/
theorem nonempty_equiv_of_sphericalCharacters [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M] {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [MeasurableSpace N] [BorelSpace N] [T2Space N] [LocallyCompactSpace N]
    [TotallyDisconnectedSpace N] {μN : Measure N} [μN.IsHaarMeasure] {V : OpenSubgroup N}
    (C' : SphericalTraceChart p r μN V) (hV : IsCompact (V : Set N))
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ M X) (σ : Representation ℂ N Y)
    (hρ : IsAdmissible ρ) (hσ : IsAdmissible σ) (hρi : ρ.IsIrreducible) (hσi : σ.IsIrreducible)
    (hρdim : Module.finrank ℂ (fixedVectors ρ U.toSubgroup) = 1)
    (hσdim : Module.finrank ℂ (fixedVectors σ V.toSubgroup) = 1)
    (χ : HeckeAlgebra.Corner μG U hU →ₐ[ℂ] ℂ) (χ' : HeckeAlgebra.Corner μN V hV →ₐ[ℂ] ℂ)
    (hχ : ∀ a x, cornerAction μG ρ hρ.1 U hU a x = χ a • x)
    (hχ' : ∀ a x, cornerAction μN σ hσ.1 V hV a x = χ' a • x)
    (heq : χ.comp (C.pullback hU) = χ'.comp (C'.pullback hV)) :
    Nonempty (Representation.Equiv (ρ.comp C.chart.symm.toMonoidHom)
      (σ.comp C'.chart.symm.toMonoidHom)) := by
  let : T2Space MatrixGL := (CompletionPadic.padicField p).canonicalGeneralLinearT2Space (r + 1)
  let : LocallyCompactSpace MatrixGL := C.chart.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : TotallyDisconnectedSpace MatrixGL := C.chart.toHomeomorph.totallyDisconnectedSpace
  let π : Representation ℂ MatrixGL X := ρ.comp C.chart.symm.toMonoidHom
  let π' : Representation ℂ MatrixGL Y := σ.comp C'.chart.symm.toMonoidHom
  have hπ : IsAdmissible π := isAdmissible_comp_continuousMulEquiv ρ C.chart.symm hρ
  have hπ' : IsAdmissible π' := isAdmissible_comp_continuousMulEquiv σ C'.chart.symm hσ
  have hπi : π.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff ρ C.chart.symm).mpr hρi
  have hπi' : π'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff σ C'.chart.symm).mpr hσi
  have hd : Module.finrank ℂ (fixedVectors π (K₀).toSubgroup) = 1 := by
    rw [fixedVectors_comp_symm C.chart U K₀ C.mem_iff ρ]
    exact hρdim
  have hd' : Module.finrank ℂ (fixedVectors π' (K₀).toSubgroup) = 1 := by
    rw [fixedVectors_comp_symm C'.chart V K₀ C'.mem_iff σ]
    exact hσdim
  apply Character.nonempty_equiv_of_distribution_cornerTest_eq_of_finrank_one
    ν₀ K₀ hK₀ π hπ hπi π' hπ' hπi' hd hd'
  intro a
  calc
    _ = χ (C.pullback hU a) := Character.distribution_cornerTest_comp_symm C.chart μG ν₀
      C.measurePreserving ρ hρ U hU K₀ hK₀ C.mem_iff χ hρdim hχ a
    _ = χ' (C'.pullback hV a) := DFunLike.congr_fun heq a
    _ = _ := (Character.distribution_cornerTest_comp_symm C'.chart μN ν₀
      C'.measurePreserving σ hσ V hV K₀ hK₀ C'.mem_iff χ' hσdim hχ' a).symm

end SphericalTraceChart

end Local

section Summand

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  {U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))}
  {μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p))}
  [∀ p, (μp p).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}
  {P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace P]

namespace RestrictedTraceSummand

variable (A : RestrictedTraceSummand hG U hU μp μinf P) (hd : A.fixedDim p = 1)
  (C : SphericalTraceChart p r (μp p) (U p))

local notation "Rₚ" => MonoidHom.comp (canonicalL2RightAction F G centralSplitTorusCharacter hG)
  (ofPlace F G (Sum.inr p))

/-- The corner character from the local fixed line acts on the ambient smooth fixed
vectors of the summand, which include a nonzero vector from the same line. -/
theorem hasCornerCharacterOn :
    HasCornerCharacterOn (μp p) (U p) (hU p) Rₚ P (A.character p hd) := by
  refine ⟨?_, A.character_on_summand p hd⟩
  have hpos : 0 < A.fixedDim p := hd.symm ▸ Nat.one_pos
  have : Nontrivial (fixedVectors (A.ρ p) (U p).toSubgroup) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors (A.ρ p) (U p).toSubgroup)
  obtain ⟨j, hj, hP, hi⟩ := A.localOccurrence p
  let f := LinearMap.intertwiningMap_of_isIntertwiningMap (A.ρ p) Rₚ j hi
  have := A.irreducible p
  have hf : Function.Injective f := by
    rcases Representation.IsIrreducible.injective_or_eq_zero f with hf | hf
    · exact hf
    · exact (hj (congrArg Representation.IntertwiningMap.toLinearMap hf)).elim
  let fU := fixedVectorsMap f (U p).toSubgroup
  have hfU : Function.Injective fU := fixedVectorsMap_injective f hf _
  have hy : fU x ≠ 0 := fun he => hx (hfU (he.trans fU.map_zero.symm))
  let E := smoothPartFixedVectorsEquiv Rₚ (U p)
  exact ⟨E.symm (fU x), hP ⟨x, rfl⟩, E.symm.map_ne_zero_iff.mpr hy⟩

/-- The character of a spectral summand read in the common spherical corner. -/
def sphericalCharacter : H₀ →ₐ[ℂ] ℂ :=
  (A.character p hd).comp (C.pullback (hU p))

theorem norm_sphericalCharacter_le (a : H₀) :
    ‖A.sphericalCharacter hd C a‖ ≤ ∫ y, ‖a y‖ ∂ν₀ := by
  rw [← C.integral_norm_pullback (hU p) a]
  exact A.character_bound p hd (C.pullback (hU p) a)

theorem sphericalCharacter_star (a : H₀) :
    A.sphericalCharacter hd C (star a) =
      starRingEnd ℂ (A.sphericalCharacter hd C a) := by
  simp only [sphericalCharacter, AlgHom.comp_apply, C.pullback_star]
  exact A.character_star p hd _

theorem hasSphericalHeckeCharacterOn :
    DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn
      ((Rₚ).comp C.chart.symm.toMonoidHom) P (A.sphericalCharacter hd C) :=
  C.hasSphericalHeckeCharacterOn (hU p) (A.hasCornerCharacterOn hd)

end RestrictedTraceSummand

end Summand

end Langlands.TraceFormula
