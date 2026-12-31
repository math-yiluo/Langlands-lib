import Langlands.TraceFormula.TwistedDiscrete.RelativeSplitChamber
import Langlands.Analysis.HilbertProfileInterpolation
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding

/-! # Relative truncation as a Hilbert-valued function of the split height -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical ComplexConjugate InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓓 : InductionData F G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (S : Finset (characterLattice T))

set_option quotPrecheck false
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δf" => simpleFinset ν 𝓓.hG hi
local notation "J" => (𝓕).finsetIndex S
local notation "X" => ((𝓕).relativeSimpleRoots J → ℝ)
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × 𝓓.K
local notation "mG" => AdelicGroupPoints.map F M G ((𝓕).l J ≫ (𝓕).p J)
local notation "z" => (𝓕).relativeSplitAdelicPoint J
local notation "δ" => (𝓕).relativeSplitCoordinateDensity J
local notation "dY" => (𝓕).leviCompactMeasure J (isIwasawaCompact_familyBot 𝓓.hG hi hν hK)
local notation "H" => Lp ℂ 2 (dY)
local notation "C" => FinitePlotSmoothRationalFunctions F G
local notation "tr" => relativeTruncation 𝓓.hG hi D hK hρ S
local notation "cut" => relativeSplitCutoff 𝓓.hG hi hν D hK hρ S
local notation "Ω" => fun Tp => relativeSplitChamber (𝓕) J
  (relativeChamberBase 𝓓.hG hi hν D S Tp)

/-- Relative truncation evaluated at the split point times the Levi and compact coordinates. -/
def relativeTailValue (Tp : V T) (f : C) (c : X) (y : Y) : ℂ :=
  tr Tp (evaluate F G f.val) (z c * (mG y.1.val * y.2.val))

local notation "valT" => relativeTailValue 𝓓 hi hν D hK hρ S

/-- Normalize the profile for Lebesgue measure in the coroot coordinates. -/
def relativeTailProfile (Tp : V T) (f : C) (c : X) (y : Y) : ℂ :=
  Real.sqrt (δ c).toReal • valT Tp f c y

local notation "pT" => relativeTailProfile 𝓓 hi hν D hK hρ S

/-- The scalar integrand of the inner Levi-compact integration. -/
def relativeTailKernel (Tp : V T) (f g : C) (c : X) (y : Y) : ℂ :=
  cut Tp c * (valT Tp g c y * conj (valT Tp f c y))

local notation "K₀" => relativeTailKernel 𝓓 hi hν D hK hρ S

theorem measurable_relativeTailValue (hS : S ⊆ Δf) (Tp : V T) (f : C) (c : X) :
    Measurable (valT Tp f c) := by
  have hf := locallyBoundedInvariant_of_continuousRational f.val
  have hm := measurable_relativeTruncation 𝓓.hG hi hν D hK hρ hS Tp hf.1
    (fun _ _ r hr => hf.2.2 r (rationalImage_le_rationalSubgroup _ hr))
  have hc : Continuous (fun y : Y => z c * (mG y.1.val * y.2.val)) :=
    continuous_const.mul (((mG).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))
  exact hm.comp hc.measurable

theorem ae_memLp_relativeTailProfile (hS : S ⊆ Δf) (Tp : V T) (f : C)
    (h : ∀ᵐ c ∂(volume : Measure X), Integrable (K₀ Tp f f c) (dY)) :
    ∀ᵐ c ∂(volume.restrict ((Ω) Tp)), MemLp (pT Tp f c) 2 (dY) := by
  have ho : IsOpen ((Ω) Tp) := relativeSplitChamber.isOpen _ _ _
  filter_upwards [ae_restrict_mem ho.measurableSet, ae_restrict_of_ae h] with c hc hI
  have hcut : cut Tp c = 1 := by
    rw [relativeSplitCutoff_eq _ _ _ _ _ _ _ hS, ite_eq_left hc]
  have hm := measurable_relativeTailValue 𝓓 hi hν D hK hρ S hS Tp f c
  suffices MemLp (valT Tp f c) 2 (dY) from this.const_smul (Real.sqrt (δ c).toReal)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine hI.norm.congr (Eventually.of_forall fun y => ?_)
  simp only [relativeTailKernel, hcut, one_mul, norm_mul, RCLike.norm_conj, sq]

/-- The vector at every height is represented by the normalized scalar restriction. -/
def IsRelativeTailSection (Tp : V T) (f : C) (u : X → H) : Prop :=
  Continuous u ∧ (∀ c, ⇑(u c) =ᵐ[dY] pT Tp f c) ∧
  ∃ (k d : ℕ) (r : Fin k → X →ₗ[ℝ] ℂ), (∀ j, IsDecreasingRelativeMode (𝓕) J (r j)) ∧
    HasHilbertProfiles (polyExpSpace r d) u

local notation "Sec" => IsRelativeTailSection 𝓓 hi hν D hK hρ S

variable {𝓓 S} {n : ℕ} {Z : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : Lp ℂ 2 (canonicalMeasure F G)}
  {s : ℝ}

/-- Almost-everywhere diagonal integrability supplies values on the walls as well.
The exponent list and degree bound precede the choice of truncation parameter. -/
theorem RepresentsEigenrow.relative_sections {f : C} (hf : RepresentsEigenrow 𝓓 Z U x s f)
    (hS : S ⊂ Δf) :
    ∃ (k d : ℕ) (r : Fin k → X →ₗ[ℝ] ℂ), (∀ j, IsDecreasingRelativeMode (𝓕) J (r j)) ∧
      ∀ Tp : V T, (∀ᵐ c ∂(volume : Measure X), Integrable (K₀ Tp f f c) (dY)) →
        ∃ u : X → H, Sec Tp f u ∧ HasHilbertProfiles (polyExpSpace r d) u := by
  obtain ⟨k, d, r, hr, hle⟩ := hf.truncated_height_modes hi hν D hK hρ hS
  refine ⟨k, d, r, hr, fun Tp hI => ?_⟩
  have hm (y : Y) : (fun c => pT Tp f c y) ∈ polyExpSpace r d :=
    hle Tp (relativeHeightModes.mem (𝓕) J _ (mG y.1.val * y.2.val))
  have ha := ae_memLp_relativeTailProfile 𝓓 hi hν D hK hρ S hS.1 Tp f hI
  have ho : IsOpen ((Ω) Tp) := relativeSplitChamber.isOpen _ _ _
  have hn : ((Ω) Tp).Nonempty := relativeSplitChamber.nonempty _ _ _
  let _ := finiteDimensional_polyExpSpace r d
  have hsep (p) (hp : p ∈ polyExpSpace r d)
      (hz : ∀ c, MemLp (pT Tp f c) 2 (dY) → p c = 0) : p = 0 := by
    have he : p =ᵐ[volume.restrict ((Ω) Tp)] (fun _ => 0) := ha.mono hz
    have heq := Measure.eqOn_open_of_ae_eq he ho
      (continuous_of_mem_polyExpSpace hp).continuousOn continuousOn_const
    have hpe := PolyExpLimit.mem_loose_of_isPolyExpWithin (isPolyExpWithin_of_mem_polyExpSpace hp)
    exact funext (PolyExpLimit.eq_zero_of_eqOn_open hpe ho hn fun _ hc => heq hc)
  obtain ⟨u, hu, he⟩ := exists_hilbertProfiles_of_separating _ hm hsep
  exact ⟨u, ⟨hu.continuous (fun _ h => continuous_of_mem_polyExpSpace h), he, k, d, r, hr, hu⟩, hu⟩

variable {hi hν D hK hρ} {Tp : V T}

theorem IsRelativeTailSection.unique {f : C} {u v : X → H}
    (hu : Sec Tp f u) (hv : Sec Tp f v) : u = v :=
  funext fun c => Lp.ext ((hu.2.1 c).trans (hv.2.1 c).symm)

/-- Pairing the profiles absorbs the entire density. This identity is pointwise
in the height variable, including outside the chamber. -/
theorem IsRelativeTailSection.pair {f g : C} {u v : X → H}
    (hu : Sec Tp f u) (hv : Sec Tp g v) (c : X) :
    (δ c).toReal • (∫ y, K₀ Tp f g c y ∂dY) = cut Tp c * ⟪u c, v c⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, ← integral_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu.2.1 c, hv.2.1 c] with y hy hy'
  rw [hy, hy', relativeTailProfile, relativeTailProfile, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, smul_smul, Real.mul_self_sqrt ENNReal.toReal_nonneg,
    RCLike.inner_apply', relativeTailKernel, Complex.real_smul, Complex.real_smul]
  ring

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
