import Langlands.TraceFormula.TwistedDiscrete.RelativeTailHilbert
import Langlands.Stabilization.Spectral.RelativeTailSplit

/-! # The truncation tail as a sum of chamber Gram matrices -/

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
open Langlands.Stabilization.Spectral Langlands.Archimedean
open scoped NNReal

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
local notation "δ" => (𝓕).relativeSplitCoordinateDensity J
local notation "dY" => (𝓕).leviCompactMeasure J (isIwasawaCompact_familyBot 𝓓.hG hi hν hK)
local notation "H" => Lp ℂ 2 (dY)
local notation "C" => FinitePlotSmoothRationalFunctions F G
local notation "Ω" => fun Tp => relativeSplitChamber (𝓕) J
  (relativeChamberBase 𝓓.hG hi hν D S Tp)
local notation "K₀" => relativeTailKernel 𝓓 hi hν D hK hρ S
local notation "Sec" => IsRelativeTailSection 𝓓 hi hν D hK hρ S

/-- The measure in the coroot variables after absorbing the density into both rows. -/
abbrev relativeTailMeasure (Tp : V T) : Measure X := volume.restrict ((Ω) Tp)

/-- Sections retain their values on all heights, before passing to chamber equivalence classes. -/
abbrev RelativeTailFunction := X → H

/-- The iterated integral in split coordinates has this outer integrand. -/
def relativeTailOuter (Tp : V T) (f g : C) (c : X) : ℂ :=
  (δ c).toReal • ∫ y, K₀ Tp f g c y ∂dY

local notation "dX" => relativeTailMeasure 𝓓 hi hν D S
local notation "outerT" => relativeTailOuter 𝓓 hi hν D hK hρ S

section Chamber
variable {𝓓 hi hν D hK hρ S} {Tp : V T}

theorem IsRelativeTailSection.outer_eq {f g : C} {u v : X → H}
    (hu : Sec Tp f u) (hv : Sec Tp g v) (hS : S ⊆ Δf) :
    outerT Tp f g = ((Ω) Tp).indicator (fun c => ⟪u c, v c⟫_ℂ) := by
  funext c
  rw [relativeTailOuter, hu.pair hv, relativeSplitCutoff_eq _ _ _ _ _ _ _ hS]
  by_cases hc : c ∈ (Ω) Tp <;> simp [hc]

theorem IsRelativeTailSection.memLp {f : C} {u : X → H}
    (hu : Sec Tp f u) (hS : S ⊆ Δf) (hI : Integrable (outerT Tp f f)) :
    MemLp u 2 (dX Tp) := by
  have ho : IsOpen ((Ω) Tp) := relativeSplitChamber.isOpen _ _ _
  rw [hu.outer_eq hu hS, integrable_indicator_iff ho.measurableSet] at hI
  refine (memLp_two_iff_integrable_sq_norm hu.1.aestronglyMeasurable).mpr ?_
  refine hI.norm.congr (Eventually.of_forall fun c => ?_)
  exact (inner_self_re_eq_norm (𝕜 := ℂ) (u c)).symm.trans (inner_self_eq_norm_sq _)

theorem IsRelativeTailSection.integral_eq_inner {f g : C} {u v : X → H}
    (hu : Sec Tp f u) (hv : Sec Tp g v) (hS : S ⊆ Δf)
    (mu : MemLp u 2 (dX Tp)) (mv : MemLp v 2 (dX Tp)) :
    (∫ c, outerT Tp f g c) = ⟪mu.toLp u, mv.toLp v⟫_ℂ := by
  have ho : IsOpen ((Ω) Tp) := relativeSplitChamber.isOpen _ _ _
  rw [hu.outer_eq hv hS, integral_indicator ho.measurableSet, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mu.coeFn_toLp, mv.coeFn_toLp] with c hc hc'
  rw [hc, hc']

end Chamber

local notation "Faces" => ↥((Δf).powerset.erase (Δf))
local notation "L²G" => Lp ℂ 2 (canonicalMeasure F G)

/-- Joint realization of the entire complementary Gram matrix, with continuous
representatives on every proper face and a single choice of section per row. -/
def HasRelativeTailGram (Tp : V T) (w : Finset (characterLattice T) → ℝ≥0)
    (E : Submodule ℂ (L²G)) [CompleteSpace E] {I : Type} (e : I → L²G) (f : I → C) : Prop :=
  ∃ u : ∀ A : Faces, I → RelativeTailFunction 𝓓 hi hν hK A.val,
    (∀ A j, IsRelativeTailSection 𝓓 hi hν D hK hρ A.val Tp (f j) (u A j)) ∧
    ∃ m : ∀ A j, MemLp (u A j) 2 (relativeTailMeasure 𝓓 hi hν D A.val Tp),
    ∀ j k, ⟪e j, e k - E.starProjection (e k)⟫_ℂ =
      ∑ A : Faces, (w A.val : ℂ) * ⟪(m A j).toLp (u A j), (m A k).toLp (u A k)⟫_ℂ

/-- The split pairing supplies a common threshold and weights for arbitrary
families of represented eigenrows. No proper constant term is required to vanish. -/
theorem exists_relativeTailGram (hs : RelativeTailSplitStatement)
    (h : IsMaximalFaceCompact hi hν 𝓓) :
    ∃ c : ℝ, ∃ w : Finset (characterLattice T) → ℝ≥0, (∀ A, 0 < w A) ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
    ∀ (E : Submodule ℂ (L²G)) [CompleteSpace E], IsCanonicalTruncation 𝓓.hG hi D h.1 hρ Tp E →
    ∀ {I : Type} {e : I → L²G} {f : I → C} {s : I → ℝ},
      (∀ j, ∃ (n : ℕ) (Z : Fin n → smoothModel F 𝓓.d)
        (U : OpenSubgroup (FiniteAdelicGroupPoints F G)), RepresentsEigenrow 𝓓 Z U (e j) (s j) (f j)) →
      HasRelativeTailGram 𝓓 hi hν D h.1 hρ Tp w E e f := by
  obtain ⟨c, w, hw, hc⟩ := hs 𝓓 hi hν D h.1 hρ h.2.1 h.2.2.1
  refine ⟨c, w, hw, ?_⟩
  intro Tp hTp E _ hE I e f s hf
  have hsub (A : Faces) : A.val ⊂ Δf := by
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp A.property
    have ha := Finset.mem_powerset.mp hp
    exact ⟨ha, fun ht => hne (Finset.Subset.antisymm ha ht)⟩
  have hex (A : Faces) (j : I) : ∃ v : RelativeTailFunction 𝓓 hi hν h.1 A.val,
      IsRelativeTailSection 𝓓 hi hν D h.1 hρ A.val Tp (f j) v ∧
      MemLp v 2 (relativeTailMeasure 𝓓 hi hν D A.val Tp) := by
    obtain ⟨n, Z, U, hj⟩ := hf j
    obtain ⟨_, _, _, _, hr⟩ := hj.relative_sections hi hν D h.1 hρ (hsub A)
    have hd := (hc Tp hTp hj hj).1 A.val A.property
    obtain ⟨v, hv, _⟩ := hr Tp hd.1
    exact ⟨v, hv, hv.memLp (hsub A).1 hd.2⟩
  choose u hu m using hex
  refine ⟨u, hu, m, ?_⟩
  intro j k
  obtain ⟨_, _, _, hj⟩ := hf j
  obtain ⟨_, _, _, hk⟩ := hf k
  have hp := (hc Tp hTp hj hk).2 E hE
  rw [← Finset.sum_coe_sort] at hp
  refine hp.trans (Finset.sum_congr rfl ?_)
  intro A _
  exact congrArg ((w A.val : ℂ) * ·)
    ((hu A j).integral_eq_inner (hu A k) (hsub A).1 (m A j) (m A k))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
