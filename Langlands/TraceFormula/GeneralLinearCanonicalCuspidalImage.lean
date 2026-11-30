import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement
import Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Global.GeneralLinearLocalInclusionComparison
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-!
# Tests cuspidal at one place have cuspidal image in the canonical `L²([GL_n])`

Let `E` be a number field and `f` a test function on `GL_n(𝔸_E)` all of whose two-sided
translates have vanishing constant terms as functions of the component at one finite place `u`.
The theorem `generalLinear_canonicalIntegratedAction_mem_cuspidal` shows that the operator
`R(f)` on the canonical `L²([GL_n])` takes values in the cuspidal subspace. See
`GeneralLinearCanonicalCuspidalImage.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange (HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance cuspidalImageIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalImageSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option maxHeartbeats 1600000 in
/-- **Cuspidal image of a test function cuspidal at one place.** Let `f` be a test function on
`GL_n(𝔸_E)` such that, for all `x y`, the function `g ↦ f (x · ι_u(g) · y)` on `GL_n(E_u)` has
vanishing constant terms. Then `R(f)` maps the canonical `L²([GL_n])` into its cuspidal
subspace. -/
theorem generalLinear_canonicalIntegratedAction_mem_cuspidal (E : Type) [Field E]
    [NumberField E] (n : ℕ) (hG : IsConnectedReductive GLₙ)
    (f : AdelicGroupPoints E GLₙ → ℂ) (hf : IsAdelicTestFunction E GLₙ f)
    (u : Langlands.Global.FinitePlace E)
    (hvan : ∀ x y : AdelicGroupPoints E GLₙ,
      HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
        f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y)))
    (hfI : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ)))
    (φ : Lp ℂ 2 (canonicalMeasure E GLₙ)) :
    canonicalIntegratedAction E GLₙ hG f hfI φ ∈
      canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter parabolicDynamic hG := by
  let m := GeneralLinearGroupPoints.adelicHomeomorph E n
  let f' : AdelicGL E n → ℂ := fun x => f (m.symm x)
  have hf'f (x : AdelicGroupPoints E GLₙ) : f' (m x) = f x := by
    change f (m.symm (m x)) = f x
    rw [m.symm_apply_apply]
  have hins (g : GeneralLinear n (FiniteCompletion E u)) :
      m.symm (AdelicGL.ofFinite E n (FiniteAdelicGL.localInclusion E n u g)) =
        ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) := by
    apply m.injective
    rw [m.apply_symm_apply, GeneralLinearGroupPoints.adelicHomeomorph_ofPlace E n u]
    congr 2
    exact ((localGLEquiv E n (.inr u)).apply_symm_apply g).symm
  have hvan' (x y : AdelicGL E n) :
      HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
        f' (x * AdelicGL.ofFinite E n (FiniteAdelicGL.localInclusion E n u g) * y)) := by
    have h := hvan (m.symm x) (m.symm y)
    convert h using 2 with g
    change f (m.symm (x * _ * y)) = _
    rw [map_mul, map_mul, hins]
  have hcont : Continuous f' := hf.1.1.comp m.symm.continuous
  have hsupp : HasCompactSupport f' := hf.2.1.comp_homeomorph m.symm.toHomeomorph
  have hblock := generalLinearCuspFormLocalVanishing.{0} E n u f' hvan'
  have hrad (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints E GLₙ) :
      ∫ z, f (x * (z : AdelicGroupPoints E GLₙ) * y)
        ∂properParabolicHaarMeasure E GLₙ parabolicDynamic hG P = 0 := by
    have h := generalLinearRadicalIntegralVanishing.{0} E n parabolicDynamic hG u f' hcont hsupp
      hblock P x y
    convert h using 2
    funext z
    exact (hf'f _).symm
  let hs := isSplitComponent_canonicalComponent E GLₙ
  let hj := isSplitComponent_canonicalRestrictionComponent E GLₙ
  let hi := canonical_characterRestrict_injective E GLₙ centralSplitTorusCharacter hG
  let := canonical_finiteIndex E GLₙ hG
  let := normOneHaarRightInvariant E GLₙ hG.smooth hG.connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let T := canonicalTorus E GLₙ
  let i := canonicalComponent E GLₙ
  let U := canonicalL2Equiv E GLₙ
  let fC : C_c(AdelicGroupPoints E GLₙ, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
  have himage := groupSchemeCuspidalImage.{0} E GLₙ parabolicDynamic hG T i hi I e hs.1.2 fC
    hfI hrad (U.symm φ)
  let B := haarQuotientL2IntegratedAction E GLₙ T i hi I e hs.1.2 Measure.haar f hfI
  have hU : U (B (U.symm φ)) = canonicalIntegratedAction E GLₙ hG f hfI φ :=
    (splitComponentL2Equiv_integratedAction E GLₙ hi hj hs Measure.haar f hfI I e
      (U.symm φ)).trans (congrArg _ (U.apply_symm_apply φ))
  rw [← hU]
  apply (mem_canonicalFullAEL2CuspidalSubmodule_iff E GLₙ centralSplitTorusCharacter
    parabolicDynamic hG _).mpr
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact himage

end Langlands.TraceFormula
