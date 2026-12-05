import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.TraceFormula.GroupSchemeCuspidalLocalOccurrenceProof
import Langlands.TraceFormula.IsotypicTrace.CuspidalOccurrenceReduction
import Langlands.TraceFormula.IsotypicTrace.CharacterTwistFactorization

/-!
# Cuspidal character-twisted trace vanishing from a single local factor

Let `R` be the integrated right action on `L²` of a split test function `fv ⊗ fw`, with `fv` at
a finite place `v`, and let `J` be a bounded operator on `L²` with
`J ∘ π(a) = χ(a) • π(a) ∘ J` for a character `χ` of `G(𝔸_F)` whose restriction to `G(F_v)` is
trivial on an open subgroup. If `R` is trace class with cuspidal range and the twisted trace
`tr(ρ(fv) ∘ A)` vanishes for every irreducible admissible `ρ` of `G(F_v)` and every bijective
`A` with `A ∘ ρ(y) = χ(y) • ρ(y) ∘ A`, then `tr(R ∘ J) = 0`
(`cuspidalCharacterTwistedTrace_eq_zero_of_local`). See the paired Markdown.
-/

noncomputable section

universe u uH

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

private theorem projection_restrictAction_of_inner {A H : Type*} [Group A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : A →* (H →L[ℂ] H)) (hinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (P : Submodule ℂ H) [CompleteSpace P] (hP : ∀ a, ∀ x ∈ P, π a x ∈ P)
    (a : A) (x : H) :
    P.orthogonalProjectionOnto (π a x) =
      IsotypicTrace.restrictAction π P hP a (P.orthogonalProjectionOnto x) := by
  apply Subtype.ext
  change P.starProjection (π a x) = π a (P.starProjection x)
  apply P.eq_starProjection_of_mem_of_inner_eq_zero (hP a _ (P.starProjection_apply_mem x))
  intro y hy
  let z := π a⁻¹ y
  have hz : z ∈ P := hP _ y hy
  have haz : π a z = y := by
    change π a (π a⁻¹ y) = y
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← haz, ← map_sub, hinner]
  exact P.starProjection_inner_eq_zero x z hz

/-- A nonzero operator covariant by a scalar character under an action without nontrivial
closed invariant subspaces is injective. -/
private theorem injective_of_characterCovariant {A H : Type*} [Group A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : A →* (H →L[ℂ] H))
    (hirr : ∀ P : Submodule ℂ H, IsClosed (P : Set H) →
      (∀ a, ∀ x ∈ P, π a x ∈ P) → P = ⊥ ∨ P = ⊤)
    (χ : A → ℂ) (J : H →L[ℂ] H) (hJ : J ≠ 0)
    (hcov : ∀ a x, J (π a x) = χ a • π a (J x)) :
    Function.Injective J := by
  have hinv : ∀ a, ∀ x ∈ LinearMap.ker J.toLinearMap, π a x ∈ LinearMap.ker J.toLinearMap := by
    intro a x hx
    change J x = 0 at hx
    change J (π a x) = 0
    rw [hcov, hx, map_zero, smul_zero]
  rcases hirr _ J.isClosed_ker hinv with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exact (hJ (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp h))).elim

section

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1000000 in
private theorem localFactor_compression_characterTrace_eq_zero
    (v : Langlands.Global.FinitePlace F)
    [MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [BorelSpace (PlaceGroupPoints F G (.inr v))]
    [LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : AdelicGroupPoints F G →* (H →L[ℂ] H)) (hnorm : ∀ a x, ‖π a x‖ = ‖x‖)
    (hcont : ∀ x, Continuous fun a => π a x)
    (hinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (P : Submodule ℂ H) [CompleteSpace P] (hinv : ∀ a, ∀ x ∈ P, π a x ∈ P)
    (hirr : ∀ Q : Submodule ℂ H, Q ≤ P → IsClosed (Q : Set H) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = P)
    (μv : Measure (PlaceGroupPoints F G (.inr v))) [μv.IsHaarMeasure]
    (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure]
    (χ : AdelicGroupPoints F G →* Circle)
    (hχv : ∃ K₀ : OpenSubgroup (PlaceGroupPoints F G (.inr v)),
      ∀ g ∈ K₀, χ (ofPlace F G (.inr v) g) = 1)
    (J : H →L[ℂ] H) (hJ : ∀ a x, J (π a x) = (χ a : ℂ) • π a (J x))
    (fv : SchwartzBruhat (PlaceGroupPoints F G (.inr v)))
    (fw : AdelicGroupPoints F G → ℂ) (hfw : ∀ g x, fw (g * ofPlace F G (.inr v) x) = fw g)
    (hf : Integrable (fun g => fv (atPlace F G (.inr v) g) * fw g) ν)
    (R : H →L[ℂ] H)
    (hR : ∀ x, R x = ∫ a, (fv (atPlace F G (.inr v) a) * fw a) • π a x ∂ν)
    (hTC : IsTraceClass (P.orthogonalProjectionOnto ∘L (R ∘L J) ∘L P.subtypeL))
    (hOcc : ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V) (_ : IsAdmissible ρ),
      ρ.IsIrreducible ∧
      ∃ j : V →ₗ[ℂ] H, j ≠ 0 ∧ LinearMap.range j ≤ P ∧
        ∀ y x, j (ρ y x) = π (ofPlace F G (.inr v) y) (j x))
    (hlocal : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → ∀ A : V →ₗ[ℂ] V, Function.Bijective A →
        (∀ y w, A (ρ y w) = (χ (ofPlace F G (.inr v) y) : ℂ) • ρ y (A w)) →
        BaseChange.twistedDistribution μv ρ hρ A fv = 0) :
    operatorTrace (P.orthogonalProjectionOnto ∘L (R ∘L J) ∘L P.subtypeL) = 0 := by
  classical
  let πP := IsotypicTrace.restrictAction π P hinv
  let RP : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL
  let JP : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L J ∘L P.subtypeL
  have hproj := projection_restrictAction_of_inner π hinner P hinv
  have hcomp : P.orthogonalProjectionOnto ∘L (R ∘L J) ∘L P.subtypeL = RP ∘L JP := by
    ext1 x
    let y : H := J x
    change P.orthogonalProjectionOnto (R y) =
      P.orthogonalProjectionOnto (R (P.orthogonalProjectionOnto y : H))
    have hint := Langlands.Analysis.isometricActionIntegrand_integrable ν π hnorm
      (fun x => (hcont x).aestronglyMeasurable) _ hf
    rw [hR, hR, ← P.orthogonalProjectionOnto.integral_comp_comm (hint y),
      ← P.orthogonalProjectionOnto.integral_comp_comm (hint (P.orthogonalProjectionOnto y : H))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a => by
      simp only [map_smul, hproj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hcomp] at hTC ⊢
  by_cases hJP : JP = 0
  · rw [hJP, ContinuousLinearMap.comp_zero, operatorTrace_zero]
  have hcov : ∀ a x, JP (πP a x) = (χ a : ℂ) • πP a (JP x) := by
    intro a x
    change P.orthogonalProjectionOnto (J (π a x)) = _
    rw [hJ, map_smul, hproj]
    rfl
  have hirrP := IsotypicTrace.restrictAction_irreducible π P hinv hirr
  have hinj := injective_of_characterCovariant πP hirrP (fun a => (χ a : ℂ)) JP hJP hcov
  have hπPinner : ∀ a x y, inner ℂ (πP a x) (πP a y) = inner ℂ x y :=
    IsotypicTrace.restrictAction_inner π P hinv hinner
  have hπPcont := IsotypicTrace.restrict_continuous F G π hcont P hinv
  have hιcont : ∀ x : P, Continuous fun y => πP (ofPlace F G (.inr v) y) x :=
    fun x => (hπPcont x).comp (continuous_ofPlace F G _)
  have hsplit := IsotypicTrace.exists_split F G v
  obtain ⟨V, _, _, ρ, hρ, hρirr, j₀, hj₀0, hj₀P, hj₀⟩ := hOcc
  let j₀P : V →ₗ[ℂ] P := j₀.codRestrict P (fun x => hj₀P ⟨x, rfl⟩)
  have hj₀P' : ∀ y x, j₀P (ρ y x) = πP (ofPlace F G (.inr v) y) (j₀P x) :=
    fun y x => Subtype.ext (hj₀ y x)
  have hj₀P0 : j₀P ≠ 0 := by
    intro h
    apply hj₀0
    ext x
    exact congrArg (fun f : V →ₗ[ℂ] P => (f x : H)) h
  obtain ⟨Av, hAvbij, hAveq, C, hC⟩ :=
    IsotypicTrace.exists_characterTwisted_trace_factorization πP (ofPlace F G (.inr v)) ρ μv
      hπPinner hιcont hsplit hirrP hρ hρirr j₀P hj₀P' hj₀P0
      (χ.comp (ofPlace F G (.inr v))) hχv JP hinj (fun y x => hcov _ x)
  have hzeroD := hlocal V ρ hρ hρirr Av hAvbij hAveq
  by_cases hfv : fv = 0
  · subst hfv
    have hR0 : R = 0 := by
      ext1 x
      rw [hR]
      simp
    have hRP0 : RP = 0 := by
      change P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL = 0
      rw [hR0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [hRP0, ContinuousLinearMap.zero_comp, operatorTrace_zero]
  obtain ⟨νH, hνH, hmap⟩ := IsotypicTrace.exists_awayHaar F G v μv ν
  obtain ⟨X, hX, hRP⟩ := IsotypicTrace.compression_split_eq F G v π hnorm hcont P hinv μv νH ν
    hmap fv fw hfw hf hfv R hR
  change IsTraceClass ((P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL) ∘L JP) at hTC
  change operatorTrace ((P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL) ∘L JP) = 0
  rw [hRP, ContinuousLinearMap.comp_assoc] at hTC ⊢
  rw [hC fv X _ hX (IsotypicTrace.awayAction_commute F G v π hnorm hcont P hinv νH fw) hTC,
    hzeroD, zero_mul]

variable
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => haarQuotientL2BoundedRightAction F G T i hi I e hc
set_option hygiene false in
local notation "πc" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "pS" => fullAEL2CuspidalOrthogonalProjection F G hPD hG T i hi I e hc

set_option maxHeartbeats 4000000 in
/-- If the local factor of a split test function has zero `χ`-twisted trace in every irreducible
admissible representation, its global integrated operator composed with an operator covariant
by the character `χ` has zero trace, provided the operator is trace class with cuspidal
range. -/
theorem cuspidalCharacterTwistedTrace_eq_zero_of_local
    (hcompact : ∀ (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc
        Measure.haar f hf))
    (v : Langlands.Global.FinitePlace F)
    [MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [BorelSpace (PlaceGroupPoints F G (.inr v))]
    [LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (μv : Measure (PlaceGroupPoints F G (.inr v))) [μv.IsHaarMeasure]
    (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure]
    (χ : AdelicGroupPoints F G →* Circle)
    (hχv : ∃ K₀ : OpenSubgroup (PlaceGroupPoints F G (.inr v)),
      ∀ g ∈ K₀, χ (ofPlace F G (.inr v) g) = 1)
    (J : Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ) (hJcov : ∀ a x, J (π a x) = (χ a : ℂ) • π a (J x))
    (fv : SchwartzBruhat (PlaceGroupPoints F G (.inr v)))
    (fw : AdelicGroupPoints F G → ℂ) (hfw : ∀ g x, fw (g * ofPlace F G (.inr v) x) = fw g)
    (hf : Integrable (fun g => fv (atPlace F G (.inr v) g) * fw g) ν)
    (hlocal : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → ∀ A : V →ₗ[ℂ] V, Function.Bijective A →
        (∀ y w, A (ρ y w) = (χ (ofPlace F G (.inr v) y) : ℂ) • ρ y (A w)) →
        BaseChange.twistedDistribution μv ρ hρ A fv = 0) :
    let R := haarQuotientL2IntegratedAction F G T i hi I e hc ν _ hf
    IsTraceClass R → (∀ x, R x ∈ S) → operatorTrace (R ∘L J) = 0 := by
  classical
  intro R hR hrange
  let RC := fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf
  let JC : S →L[ℂ] S := pS ∘L J ∘L (S).subtypeL
  have hJC : ∀ a x, JC (πc a x) = (χ a : ℂ) • πc a (JC x) := by
    intro a x
    change pS (J (π a x)) = (χ a : ℂ) • πc a (pS (J x))
    rw [hJcov, map_smul]
    congr 1
    exact fullAEL2CuspidalOrthogonalProjection_rightAction F G hPD hG T i hi I e hc a (J x)
  have hRCJC : (S).orthogonalProjectionOnto ∘L (R ∘L J) ∘L (S).subtypeL = RC ∘L JC := by
    ext1 x
    exact fullAEL2CuspidalOrthogonalProjection_integratedAction
      F G hPD hG T i hi I e hc ν _ hf (J x)
  obtain ⟨hB, htrace⟩ := compression_trace_of_range S (R ∘L J)
    (isTraceClass_precomp R J hR) (fun x => hrange (J x))
  rw [hRCJC] at hB htrace
  obtain ⟨summands, hsummands, hsum, _⟩ :=
    groupSchemeFullAEL2CuspidalDecomposition F G hPD hG T i hi I e hc hcompact
  let _ (P : summands) : CompleteSpace P.val := (hsummands P.val P.property).2.1.completeSpace_coe
  have hinner : ∀ a x y, inner ℂ (πc a x) (πc a y) = inner ℂ x y := fun a x y =>
    (fullAEL2CuspidalRightTranslate F G hPD hG T i hi I e hc a).inner_map_map x y
  have hnorm : ∀ a x, ‖πc a x‖ = ‖x‖ :=
    norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  have hcont : ∀ x, Continuous fun a => πc a x :=
    fun x => (fullAEL2CuspidalOrbitMap F G hPD hG T i hi I e hc x).continuous
  have hterms : (fun P : summands =>
      operatorTrace (E := ↥P.val)
        (P.val.orthogonalProjectionOnto ∘L (RC ∘L JC) ∘L P.val.subtypeL)) =
      fun _ => 0 := by
    funext p
    obtain ⟨hne, _, hinv, hirr⟩ := hsummands p.val p.property
    exact localFactor_compression_characterTrace_eq_zero F G v πc hnorm hcont hinner p.val hinv
      hirr μv ν χ hχv JC hJC fv fw hfw hf RC
      (fullAEL2CuspidalIntegratedAction_apply F G hPD hG T i hi I e hc ν _ hf)
      (isTraceClass_compression p.val (RC ∘L JC) hB)
      (groupSchemeCuspidalLocalOccurrence F G hPD hG T i hi I e hc v p.val hne hinv hirr) hlocal
  have htotal := (hilbertSum_trace_hasSum (fun p : summands => p.val) hsum (RC ∘L JC) hB).2
  rw [hterms] at htotal
  exact htrace.symm.trans (htotal.unique hasSum_zero)

end

end Langlands.TraceFormula
