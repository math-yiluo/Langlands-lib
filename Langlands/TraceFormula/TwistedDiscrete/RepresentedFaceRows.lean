import Langlands.TraceFormula.TwistedDiscrete.ConstantTermElliptic
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSector
import Langlands.Automorphic.GroupSchemeInvariantFormsSubmodule
import Langlands.Global.AdelicRelativeTruncationSplitOrbit

/-! # Linear relations between represented eigenrows and their constant terms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace Langlands.Archimedean
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (𝓓 : InductionData F G)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {n : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "C" => FinitePlotSmoothRationalFunctions F G
set_option quotPrecheck false in
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom

set_option quotPrecheck false
local notation "H" => normOneTangent 𝓓.hsmooth 𝓓.hG
local notation "Aut" => automorphicFunctionsOn (AdelicGroupPoints.rationalSubgroup F G) K∞
  𝓓.rho 𝓓.hsmooth 𝓓.hcalc
local notation "ev" => fun f : C => evaluate F G f.val

section
variable {𝓓} {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {s : ℝ} {x y : Lp ℂ 2 (canonicalMeasure F G)} {f g : FinitePlotSmoothRationalFunctions F G}

/-- Linear closure of the representation condition at one eigenvalue and level. -/
theorem RepresentsEigenrow.zero : RepresentsEigenrow 𝓓 X U 0 s 0 := by
  refine ⟨(Aut).zero_mem, fun _ _ _ => rfl, Lp.coeFn_zero ℂ 2 (canonicalMeasure F G), fun _ _ _ => rfl, ?_⟩
  rw [map_zero, smul_zero]

theorem RepresentsEigenrow.add (hf : RepresentsEigenrow 𝓓 X U x s f)
    (hg : RepresentsEigenrow 𝓓 X U y s g) : RepresentsEigenrow 𝓓 X U (x + y) s (f + g) := by
  refine ⟨(Aut).add_mem hf.1 hg.1, ?_, ?_, ?_, ?_⟩
  · intro a ha z
    exact congrArg₂ (· + ·) (hf.2.1 a ha z) (hg.2.1 a ha z)
  · exact (Lp.coeFn_add x y).trans (hf.2.2.1.add hg.2.2.1)
  · intro u hu z
    exact congrArg₂ (· + ·) (hf.2.2.2.1 u hu z) (hg.2.2.2.1 u hu z)
  · rw [map_add, hf.2.2.2.2, hg.2.2.2.2, smul_add]

theorem RepresentsEigenrow.smul (hf : RepresentsEigenrow 𝓓 X U x s f) (c : ℂ) :
    RepresentsEigenrow 𝓓 X U (c • x) s (c • f) := by
  refine ⟨(Aut).smul_mem c hf.1, ?_, ?_, ?_, ?_⟩
  · intro a ha z
    exact congrArg (c * ·) (hf.2.1 a ha z)
  · refine (Lp.coeFn_smul c x).trans ?_
    filter_upwards [hf.2.2.1] with q hq using congrArg (c * ·) hq
  · intro u hu z
    exact congrArg (c * ·) (hf.2.2.2.1 u hu z)
  · rw [map_smul, hf.2.2.2.2, smul_comm]

end

/-- The ordinary constant term as a linear map on smooth rational functions. -/
def standardFaceMap (S : Finset (characterLattice T)) : C →ₗ[ℂ] (A → ℂ) :=
  let j : C →ₗ[ℂ] (𝓕).continuousInvariantSubmodule (𝓕).top := {
    toFun f := ⟨(ev) f, f.val.property, by
      rw [(𝓕).parabolicQuotientSubgroup_top]
      rintro _ ⟨q, rfl⟩ z
      exact f.val.val.property q z⟩
    map_add' _ _ := Subtype.ext rfl
    map_smul' _ _ := Subtype.ext rfl }
  ((𝓕).constantTermOnContinuous ((𝓕).le_top ((𝓕).finsetIndex S))).comp j

local notation "CT" => standardFaceMap 𝓓 hi hν

theorem standardFaceMap_apply [Mono i.hom.hom.left] (S : Finset (characterLattice T))
    (hS : S ⊆ simpleFinset ν 𝓓.hG hi) (f : C) :
    CT S f = constantTerm F i ν S ((ev) f) :=
  (constantTerm_eq_familyConstantTerm 𝓓.hG hi hν hS _).symm

/-- Discrete eigenrows with a smooth representative satisfying specified vanishing
conditions. Retain both entries so that no choice of a linear section is needed. -/
def representedFacePairs (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (D : Finset (Finset (characterLattice T))) (s : ℝ) : Submodule ℂ ((E) × C) where
  carrier := {p | p.1 ∈ discreteEigenblock 𝓓.hsmooth (H ∘ X) π₀ U s ∧
    RepresentsEigenrow 𝓓 X U p.1 s p.2 ∧ ∀ S ∈ D, CT S p.2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, RepresentsEigenrow.zero, fun S _ => map_zero (CT S)⟩
  add_mem' {p q} hp hq := ⟨Submodule.add_mem _ hp.1 hq.1, hp.2.1.add hq.2.1, fun S hS => by
    change CT S (p.2 + q.2) = 0
    rw [map_add, hp.2.2 S hS, hq.2.2 S hS, zero_add]⟩
  smul_mem' c p hp := ⟨Submodule.smul_mem _ c hp.1, hp.2.1.smul c, fun S hS => by
    change CT S (c • p.2) = 0
    rw [map_smul, hp.2.2 S hS, smul_zero]⟩

/-- A common linear endomorphism on the unbundled functions realizes the
elliptic equation on all the standard constant terms. -/
theorem exists_standardFaceOperator (X : Fin n → smoothModel F 𝓓.d) :
    ∃ L : Module.End ℂ (A → ℂ), ∀ (S : Finset (characterLattice T))
      {U : OpenSubgroup Hf} {x : E} {s : ℝ} {f : C}, RepresentsEigenrow 𝓓 X U x s f →
      L (CT S f) = (s : ℂ) • CT S f := by
  let P := InfinitePlotSmoothFunctions F G
  let D := plotSmoothEnvelopingAction F G 𝓓.hsmooth 𝓓.hcalc (ellipticElement 𝓓.hsmooth (H ∘ X))
  obtain ⟨d, hd⟩ := (P.subtype.comp D).exists_extend
  let L : Module.End ℂ (A → ℂ) := {
    toFun φ z := d (functionInfiniteSlice F G φ (finite F G z)) (infinite F G z)
    map_add' φ ψ := by
      funext z
      exact congrFun (map_add d (functionInfiniteSlice F G φ (finite F G z))
        (functionInfiniteSlice F G ψ (finite F G z))) _
    map_smul' c φ := by
      funext z
      exact congrFun (map_smul d c (functionInfiniteSlice F G φ (finite F G z))) _ }
  have hL {φ : A → ℂ} (hφ : IsAdelicSmoothFunction F G φ) :
      L φ = sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc (H ∘ X) hφ := by
    funext z
    exact congrFun (LinearMap.congr_fun hd (adelicSmoothSlice hφ (finite F G z))) (infinite F G z)
  refine ⟨L, ?_⟩
  intro S U x s f hf
  let φ := (ev) f
  let J := (𝓕).finsetIndex S
  have ht := ((𝓕).isAutomorphicOn_top_iff 𝓓.rho 𝓓.hsmooth 𝓓.hcalc K∞ φ).mpr hf.1
  have hct := constantTermAutomorphy F G (𝓕) K∞ 𝓓.rho 𝓓.hsmooth 𝓓.hrho (𝓕).top J
    ((𝓕).le_top J) φ ht
  change L ((𝓕).constantTerm J φ) = (s : ℂ) • (𝓕).constantTerm J φ
  rw [hL hct.2.1]
  refine sliceEllipticAction_constantTerm 𝓓.hsmooth 𝓓.hcalc (H ∘ X) (𝓕)
    ((𝓕).le_top J) hf.1.2.1 ht.1 hct.2.1 ?_
  rw [sliceEllipticAction_evaluate, hf.2.2.2.2]
  rfl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
