import Langlands.TraceFormula.TwistedDiscrete.ConstantTermElliptic
import Langlands.TraceFormula.TwistedDiscrete.RankOneReverseGrowth
import Langlands.Stabilization.Spectral.HeightSectionAutomorphy

/-! # The radial part of the elliptic operator and the trace criterion -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
open Langlands.Stabilization.Spectral
local notation "K∞" => 𝓓.K.comap ιi

section Radial
variable (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
local notation "H" => RealCharacterDual F (fam.P Q)

/-- The normalized radial identity along a prescribed height path. The direction
and its scale must agree with the operator. This condition makes no reference
to the discrete spectrum or to eigenvalues. -/
def HasEllipticRadialPart (Y : Fin n → smoothModel F 𝓓.d) (p : ℝ → H) : Prop :=
  ∀ {ψ : A → ℂ} (hψ : fam.IsAutomorphicOn 𝓓.hsmooth K∞ 𝓓.rho Q ψ)
    (hu : ∀ t, IsAdelicSmoothFunction F G (heightSection fam Q hK ψ (p t)))
    (g : A) (t : ℝ),
    sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc Y (hu t) g =
      heightSection fam Q hK (sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc Y hψ.2.1) (p t) g +
        deriv (deriv (fun a => heightSection fam Q hK ψ (p a) g)) t

theorem heightSection_smul (ψ : A → ℂ) (c : ℂ) (b : H) (g : A) :
    heightSection fam Q hK (c • ψ) b g = c * heightSection fam Q hK ψ b g := by
  simp only [heightSection, StandardParabolicFamily.normalizedAction, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

end Radial

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δ" => simpleRelativeRoots i ν

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "ct" => constantTerm F i ν ∅
set_option quotPrecheck false in
local notation "B" => (𝓕).bot
set_option quotPrecheck false in
local notation "C" => ((𝓕).relativeSimpleRoots B → ℝ)
variable
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "hI" => isIwasawaCompact_familyBot 𝓓.hG hi hν hK
local notation "ω" => ArthurRelative.weight 𝓓.hG hi ν D Δ α

set_option quotPrecheck false in
local notation "hLevi" => (∀ Q : StandardIndex F G (𝓕).i (𝓕).ν,
  IsMaximalCompactSubgroup F ((𝓕).M Q)
    (𝓓.K.comap (AdelicGroupPoints.map F ((𝓕).M Q) G ((𝓕).l Q ≫ (𝓕).p Q)).toMonoidHom))

/-- The trace criterion with the growth estimates and the ambient equation
discharged. The same height path works for every finite level. -/
theorem canonicalTraceClass_of_ellipticRadialPart
    (hs : InducedFormSmoothStatement) (ha : HeightSectionAutomorphyStatement)
    (hr : Δ = {α}) (hM : hLevi)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (T₀ v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v)
    (hp : HasEllipticRadialPart (𝓓 := 𝓓) (𝓕) B hI (Z ∘ X)
      (fun t => corootHeight (𝓕) B ((fun _ => ω T₀) + t • (fun _ => ω v)))) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  obtain ⟨d₀, hbound⟩ := exists_eigenrow_radialL2Bound (𝓓 := 𝓓) (hi := hi) (hν := hν) D hK hr hv
  refine canonicalTraceClass_of_rankOneHeightEquation (hi := hi) (hν := hν) (D := D) (hK := hK)
    hs hr hM hX ?_
  intro U _ _
  refine ⟨T₀, v, d₀, hv, ?_⟩
  intro W _ _ x _ _ s _ f hf
  refine ⟨?_, hbound T₀ hf⟩
  let b : C := fun _ => ω T₀
  let w : C := fun _ => ω v
  let p := fun t : ℝ => corootHeight (𝓕) B (b + t • w)
  have hψ := hf.constantTerm_automorphic (hi := hi) (hν := hν)
  have hu := fun t : ℝ => ha (𝓕) B hI hI 𝓓.hmax hM 𝓓.rho 𝓓.hsmooth 𝓓.hrho hψ (p t)
  refine ⟨hu, fun g => Eventually.of_forall fun t => ?_⟩
  have he := hp hψ (fun a => (hu a).2.1) g t
  rw [hf.constantTerm_elliptic (hi := hi) (hν := hν), heightSection_smul] at he
  exact he

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
