import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionReductionStatement
import Langlands.TraceFormula.CanonicalCuspidalSummandExpansion
import Langlands.TraceFormula.GeneralLinearCanonicalCuspidalImage
import Langlands.TraceFormula.GeneralLinearCanonicalCuspidalStrongMultiplicityOne
import Langlands.Global.AdeleQuotientCompactProof

/-!
# The spectral expansion on `L²([GL_n])` from constituent recovery

This module proves `GeneralLinearCuspidalTestSpectralExpansionReductionStatement`: Jacquet–Shalika
constituent recovery for finite families (`CuspidalEulerConstituentRecoveryStatement.{0, 0}`)
implies `GeneralLinearCuspidalTestSpectralExpansionStatement`. The proof uses the premise only
through its instance for two one-element families, which identifies two cuspidal classes with
the same Euler polynomials at almost all places.

* The family `P j` is the family of pairwise orthogonal irreducible cuspidal summands of
  `canonicalCuspidalSummandExpansion`; the trace expansion holds because a test function
  cuspidal at one place has cuspidal image (`generalLinear_canonicalIntegratedAction_mem_cuspidal`).
* For strong multiplicity one, two summands `P j` and `P k` satisfying the Hecke hypothesis meet
  in a nonzero vector, so `j = k` by orthogonality. For `n = r + 1` the summands are equal by
  `canonicalCuspidal_eq_of_cornerCharacter`. For `n = 0` the group `GL_0(𝔸_E)` is trivial, so
  `[GL_0]` is a subsingleton and its `L²` has dimension at most one.

See `GeneralLinearCuspidalTestSpectralExpansionReduction.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula

local instance expansionReductionIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance expansionReductionSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

/-- In `L²` of a measure on a subsingleton space, every vector is a scalar multiple of a given
nonzero vector. -/
theorem Lp_two_exists_eq_smul_of_subsingleton {Q : Type*} [MeasurableSpace Q] [Subsingleton Q]
    {ν : Measure Q} {x : Lp ℂ 2 ν} (hx : x ≠ 0) (y : Lp ℂ 2 ν) : ∃ c : ℂ, y = c • x := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · exact absurd (Lp.ext (Filter.Eventually.of_forall fun q => isEmptyElim q)) hx
  · have hconst (f : Lp ℂ 2 ν) (q : Q) : (f : Q → ℂ) q = (f : Q → ℂ) q₀ := by
      rw [Subsingleton.elim q q₀]
    have ha : (x : Q → ℂ) q₀ ≠ 0 := by
      intro h0
      apply hx
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 ν] with q hq
      rw [hq, hconst x q, h0]
      rfl
    refine ⟨(y : Q → ℂ) q₀ / (x : Q → ℂ) q₀, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul ((y : Q → ℂ) q₀ / (x : Q → ℂ) q₀) x] with q hq
    rw [hq, Pi.smul_apply, hconst x q, hconst y q, smul_eq_mul, div_mul_cancel₀ _ ha]

/-- The adelic points of `GL_0` form a trivial group, so `[GL_0]` is a subsingleton. -/
theorem subsingleton_canonicalQuotient_generalLinear_zero (E : Type) [Field E] [NumberField E] :
    Subsingleton (CanonicalQuotient E
      (GroupScheme.GeneralLinear.groupScheme (Fin 0) (CommRingCat.of E))) := by
  have h : Subsingleton (AdelicGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin 0) (CommRingCat.of E))) :=
    ⟨fun a b => (GeneralLinearGroupPoints.adelicHomeomorph E 0).injective
      (Units.ext (Subsingleton.elim _ _))⟩
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ a
  obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective _ b
  rw [Subsingleton.elim x y]

/-- Two irreducible cuspidal summands `P` and `Q` of the canonical `L²([GL_n])` satisfying the
Hecke hypothesis of conclusion 4 of `GeneralLinearCuspidalTestSpectralExpansionStatement` share
a nonzero vector, given constituent recovery for finite families
(`CuspidalEulerConstituentRecoveryStatement.{0, 0}`; only one-element families are used). -/
theorem exists_ne_zero_mem_of_cornerCharacter
    (hRec : Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{0, 0})
    (E : Type) [Field E] [NumberField E] (n : ℕ) (hG : IsConnectedReductive GLₙ)
    (P Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E GLₙ)))
    (hirrP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) P)
    (hP : P ≤ canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter
      parabolicDynamic hG)
    (hirrQ : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) Q)
    (hQ : Q ≤ canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter
      parabolicDynamic hG)
    (U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v))))
    (hUeq : ∀ v, (U v).toSubgroup = glIntegralSubgroup E n v)
    (μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLₙ (.inr v)))
    [∀ v, (μp v).IsHaarMeasure] (T : Finset (Langlands.Global.FinitePlace E))
    (hT : ∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
      ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
        (x : fixedVectors (smoothPart ((canonicalL2RightAction E GLₙ centralSplitTorusCharacter
          hG).comp (ofPlace E GLₙ (.inr p)))) (U p).toSubgroup),
        (x.1.1 ∈ P ∨ x.1.1 ∈ Q) →
          Hecke.cornerAction (μp p) _ (isSmooth_smoothPart _) (U p) (hU p) h x = χ h • x) :
    ∃ x ∈ P, x ∈ Q ∧ x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hirrP.2.1
  refine ⟨x, hx, ?_, hx0⟩
  cases n with
  | zero =>
    have := subsingleton_canonicalQuotient_generalLinear_zero E
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hirrQ.2.1
    obtain ⟨c, hc⟩ := Lp_two_exists_eq_smul_of_subsingleton hy0 x
    rw [hc]
    exact Q.smul_mem c hy
  | succ r =>
    have : CompactSpace (AdeleQuotient E) := compactSpace_adeleQuotient (K := E)
    have hPQ := canonicalCuspidal_eq_of_cornerCharacter E r
      (HeckeIsolation.recoveryAt_of_statement hRec) P Q hirrP hP hirrQ hQ U hU hUeq μp T hT
    rw [← hPQ]
    exact hx

set_option maxHeartbeats 1600000 in
/-- **The spectral expansion of `tr R(f)` on `L²([GL_n])` from constituent recovery.**
Jacquet–Shalika constituent recovery for finite families,
`CuspidalEulerConstituentRecoveryStatement.{0, 0}`, implies
`GeneralLinearCuspidalTestSpectralExpansionStatement`. Only the instance of the premise for two
one-element families is used. -/
theorem generalLinearCuspidalTestSpectralExpansion_of_recovery :
    GeneralLinearCuspidalTestSpectralExpansionReductionStatement := by
  intro hRec E _ _ n hG _ R Rloc
  obtain ⟨J, P, hPc, hirr, hcusp, horth, hexp⟩ := canonicalCuspidalSummandExpansion E GLₙ hG
  refine ⟨J, P, hPc, hirr, hcusp, ?_, ?_⟩
  · intro f hf u hvan hfI htc
    exact hexp f hfI htc
      (generalLinear_canonicalIntegratedAction_mem_cuspidal E n hG f hf u hvan hfI)
  · intro U hU hUeq μp _ j k T hT
    by_contra hjk
    have hT' : ∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
        ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
          (x : fixedVectors (smoothPart ((canonicalL2RightAction E GLₙ centralSplitTorusCharacter
            hG).comp (ofPlace E GLₙ (.inr p)))) (U p).toSubgroup),
          (x.1.1 ∈ P j ∨ x.1.1 ∈ P k) →
            Hecke.cornerAction (μp p) _ (isSmooth_smoothPart _) (U p) (hU p) h x = χ h • x := by
      intro p hp
      have h1 := hT p hp
      obtain ⟨χ, h2⟩ := h1
      refine ⟨χ, ?_⟩
      intro h x hx
      exact h2.2.2 h x hx
    obtain ⟨x, hxj, hxk, hx0⟩ := exists_ne_zero_mem_of_cornerCharacter hRec E n hG (P j) (P k)
      (hirr j) (hcusp j) (hirr k) (hcusp k) U hU hUeq μp T hT'
    exact hx0 (inner_self_eq_zero.mp (horth j k hjk x hxj x hxk))

end Langlands.TraceFormula
