import Langlands.TraceFormula.Ordinary.OrbitIntegral
import Langlands.TraceFormula.Ordinary.LevelExpansion

/-! # Change of Levi order in the split spectral expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

open LeviSystem

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (W : L.CharacterData.{0,v})

/-- Integral for one spherical class of `M` and an intermediate group `K`
after splitting and integration along the fibres of the relative axis. -/
def splitTerm (N M : S.Levi) (f : L.Tests N) (K : S.Levi) (σ : C.Spherical M) : ℂ :=
  if h : M ≤ K then if k : K ≤ N then
    ∫ ξ, D.term h σ ξ * W.weighted N K k (P.branch h (C.inside M σ) ξ) f ∂P.axis h
  else 0 else 0

/-- The split sum in the original order of global classes, before collecting
coefficients on the intermediate Levi groups. -/
def splitSum (N : S.Levi) (f : L.Tests N) : ℂ :=
  ∑ M : S.Levi, S.weight N M * ∑' σ : C.Spherical M, ∑ K : S.Levi, D.splitTerm W N M f K σ

variable (he : ∀ (N K : S.Levi) (k : K ≤ N) (f : L.Tests N),
  D.OrbitEstimate K (fun π => W.weighted N K k π f))

include he in
theorem summable_splitTerm (N M : S.Levi) (f : L.Tests N) (K : S.Levi) :
    Summable (D.splitTerm W N M f K) := by
  by_cases h : M ≤ K
  · by_cases k : K ≤ N
    · apply ((C.orbitEquiv M).summable_iff).mp
      have H := he N K k f
      have hs : Summable (fun p => ∫ ξ,
          D.orbitTerm h (fun π => W.weighted N K k π f) p ξ ∂P.axis h) :=
        (H.absolute M h).of_norm_bounded fun _ => norm_integral_le_integral_norm _
      apply hs.congr
      intro p
      simp only [Function.comp_apply, splitTerm, dite_eq_left h, dite_eq_left k,
        GlobalLabels.inside_orbitEquiv]
      rfl
    · apply (summable_zero : Summable (fun _ : C.Spherical M => (0 : ℂ))).congr
      intro σ
      simp [splitTerm, k]
  · apply (summable_zero : Summable (fun _ : C.Spherical M => (0 : ℂ))).congr
    intro σ
    simp [splitTerm, h]

include he in
theorem integral_intermediate (N K : S.Levi) (f : L.Tests N) :
    (∫ π, spectralCoefficient D K π * weightedTerm W.values N K π f ∂P.spectralMeasure K) =
      ∑ M : S.Levi, S.weight K M * ∑' σ, D.splitTerm W N M f K σ := by
  by_cases k : K ≤ N
  · simp only [weightedTerm, dite_eq_left k, CharacterData.values]
    rw [(he N K k f).integral_spherical]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases h : M ≤ K <;> simp [splitTerm, h, k]
  · simp [weightedTerm, splitTerm, k]

include he in
theorem splitSum_eq (N : S.Levi) (f : L.Tests N) :
    D.splitSum W N f = spectralSum P.spectralMeasure (spectralCoefficient D)
      (weightedTerm W.values) N f := by
  unfold splitSum spectralSum
  simp_rw [D.integral_intermediate W he, Finset.mul_sum, ← mul_assoc, LeviSystem.weight_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun K M =>
    S.weight N M * ∑' σ, D.splitTerm W N M f K σ)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun K _ => D.summable_splitTerm W he N M f K)]

variable (Q : B.Spectra) (hJ : ∀ N (f : L.Tests N),
  (B.group N).JAt (Q N) (L.atLevi N) t f = D.splitSum W N f)

include he hJ in
theorem weighted_expansion (N : S.Levi) (f : L.Tests N) :
    (B.group N).JAt (Q N) (L.atLevi N) t f = spectralSum P.spectralMeasure
      (spectralCoefficient D) (weightedTerm W.values) N f :=
  (hJ N f).trans (D.splitSum_eq W he N f)

include he hJ in
theorem invariant_expansion (f : L.Tests S.ambient) :
    invariantAt W.transforms Q t f = ∑ M : S.Levi, S.weight S.ambient M *
      ∫ π, spectralCoefficient D M π * invariantCharacter W M π f ∂P.spectralMeasure M :=
  invariantAt_expansion W P.spectralMeasure (spectralCoefficient D)
    (fun N K k f => (he N K k f).integrable) Q t (D.weighted_expansion W he Q hJ) f

include he in
theorem invariant_absolute (M : S.Levi) (f : L.Tests S.ambient) :
    Integrable (fun π => ‖spectralCoefficient D M π‖ * ‖invariantCharacter W M π f‖)
      (P.spectralMeasure M) :=
  integrable_norm_invariantCharacter W P.spectralMeasure (spectralCoefficient D)
    (fun N K k f => (he N K k f).integrable) M f

/-- The term from `M=N=K` has no remaining continuous parameter. -/
theorem splitTerm_self (N : S.Levi) (f : L.Tests N) (σ : C.Spherical N) :
    D.splitTerm W N N f N σ = (C.component N).data.aDisc σ.val.val *
      W.ordinary N (C.inside N σ).val f := by
  rw [splitTerm, dite_eq_left le_rfl, dite_eq_left le_rfl]
  have h : ∀ᵐ ξ ∂P.axis (le_refl N),
      P.branch (le_refl N) (C.inside N σ) ξ = (C.inside N σ).val := by
    filter_upwards [P.regular (le_refl N) (C.inside N σ)] with ξ hξ
    simpa only [P.diagonal, Multiset.singleton_inj] using hξ.symm
  calc
    _ = ∫ _ξ, (C.component N).data.aDisc σ.val.val * W.ordinary N (C.inside N σ).val f
          ∂P.axis (le_refl N) := by
      apply integral_congr_ae
      filter_upwards [h] with ξ hξ
      simp only [term_self, hξ, SpectralOperators.weighted_self]
    _ = _ := by rw [integral_const, Measure.real, P.normalized, ENNReal.toReal_one, one_smul]

/-- The ordinary trace identity compares the diagonal part of the unitary
integral with the projected discrete trace for the same test. -/
theorem discrete_part (N : S.Levi) (f : L.Tests N) (g : (C.level N).space)
    (hg : (C.component N).Estimated t ((C.level N).lift g))
    (htr : ∀ σ : C.Spherical N, σ.val.val.character (C.component N).dg ((C.level N).lift g).val =
      W.ordinary N (C.inside N σ).val f) :
    HasSum (D.splitTerm W N N f N) ((C.component N).discreteAt t (C.level N) g) := by
  refine ((C.component N).spherical_expansion t (C.level N) g hg).congr_fun fun σ => ?_
  rw [D.splitTerm_self, htr]

include he in
theorem unitary_split (f : L.Tests S.ambient) (g : (C.level S.ambient).space)
    (hg : (C.component S.ambient).Estimated t ((C.level S.ambient).lift g))
    (htr : ∀ σ : C.Spherical S.ambient, σ.val.val.character (C.component S.ambient).dg
      ((C.level S.ambient).lift g).val = W.ordinary S.ambient (C.inside S.ambient σ).val f) :
    unitaryContribution W P.spectralMeasure (spectralCoefficient D) f =
      (C.component S.ambient).discreteAt t (C.level S.ambient) g +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∑' σ, D.splitTerm W S.ambient M f S.ambient σ := by
  have H := D.integral_intermediate W he S.ambient S.ambient f
  simp only [weightedTerm, dite_eq_left le_rfl, CharacterData.values,
    SpectralOperators.weighted_self] at H
  rw [unitaryContribution, H, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.ambient),
    LeviSystem.weight_self, one_mul, (D.discrete_part W S.ambient f g hg htr).tsum_eq]

private theorem test_eq {N : S.Levi} {A A' : CentralDatum F (B.group N).G}
    {U : A.Level} {V : A'.Level} (ha : A = A') (hu : HEq U V) : ↥U.space = ↥V.space := by
  subst A'
  rw [eq_of_heq hu]

/-- The identical projected test in the discrete component's copy of the level. -/
def componentTest (C : GlobalLabels.{w} P t) (N : S.Levi) (f : L.Tests N) : (C.level N).space :=
  cast (test_eq (B := B) (N := N) (C.central N) (C.same N)).symm f

theorem componentTest_heq (C : GlobalLabels.{w} P t) (N : S.Levi) (f : L.Tests N) :
    HEq (componentTest C N f) f := cast_heq _ _

include he hJ in
/-- Separate the discrete trace, the proper inductions in the unitary term,
and the proper invariant weighted terms. -/
theorem invariant_split (f : L.Tests S.ambient)
    (hg : (C.component S.ambient).Estimated t
      ((C.level S.ambient).lift (componentTest C S.ambient f)))
    (htr : ∀ σ : C.Spherical S.ambient, σ.val.val.character (C.component S.ambient).dg
      ((C.level S.ambient).lift (componentTest C S.ambient f)).val =
        W.ordinary S.ambient (C.inside S.ambient σ).val f) :
    invariantAt W.transforms Q t f =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient f) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∑' σ, D.splitTerm W S.ambient M f S.ambient σ) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, spectralCoefficient D M π * invariantCharacter W M π f ∂P.spectralMeasure M := by
  rw [invariantAt_split W P.spectralMeasure (spectralCoefficient D)
    (fun N K k g => (he N K k g).integrable) Q t (D.weighted_expansion W he Q hJ),
    D.unitary_split W he f (componentTest C S.ambient f) hg htr]

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
