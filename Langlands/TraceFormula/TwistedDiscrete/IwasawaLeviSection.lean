import Langlands.TraceFormula.TwistedDiscrete.InducedLeviSection
import Langlands.Global.AdelicAdjunctionIwasawaMeasure
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.EisensteinConstantTerm.Height

/-! # The Levi section at arbitrary adelic arguments -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
local notation "Q" => CanonicalQuotient F M
local notation "ν" => canonicalMeasure F M
local notation "j" => (fun m => map F X.P G X.p (map F M X.P X.l m))
local notation "B" => AdelicGroupPoints F M
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (X.iU ≫ X.p))
local notation "π₀" => canonicalL2RightAction F M centralSplitTorusCharacter red
local notation "w" => (fun m => parameterPower F X.P (halfModulusParameter F X.P) (map F M X.P X.l m))

open ParabolicIwasawaMeasure InducedInnerProductIntegrable

variable {φ : AdelicGroupPoints F G → ℂ}

private theorem normalizedLeviValue_radical_levi (hφ : X.IsForm φ)
    (m b : B) (u : N) (g : A) :
    normalizedLeviValue X.p X.l φ m (u.val * j b * g) =
      w b * normalizedLeviValue X.p X.l φ (m * b) g := by
  have hu : j m * u.val * (j m)⁻¹ ∈ parabolicUnipotentImage F X.p X.iU :=
    conj_mem_adelicPoints_range X.p X.iU X.hUR.1.isNormal (map F M X.P X.l m) u.property
  have hw : w b * parameterPower F X.P (-halfModulusParameter F X.P) (map F M X.P X.l b) = 1 := by
    rw [← parameterPower_add, add_neg_cancel, parameterPower_zero]
  unfold normalizedLeviValue
  rw [show j m * (u.val * j b * g) = j m * u.val * (j m)⁻¹ * (j m * (j b * g)) by group,
    hφ.1.1 _ (Subgroup.mem_sup_left hu), map_mul, parameterPower_mul, map_mul,
    mul_assoc (j m), ← mul_assoc (w b)]
  rw [mul_left_comm (w b), hw, mul_one]

private theorem leviSection_iwasawa_ae (hφ : X.IsForm φ) (u : N) (b : B) (k : D.K) :
    ⇑(w b • π₀ b (X.leviSection hφ k) : L²) =ᵐ[ν]
      fun q : Q => normalizedLeviValue X.p X.l φ q.out (u.val * j b * k.val) := by
  have he := canonicalL2RightAction_ae_eq red
    (u := fun m => normalizedLeviValue X.p X.l φ m k.val)
    (normalizedLeviValue_invariant X.p X.l hφ.1.1 hφ.2.1 k.val) b (X.leviSection_ae hφ k)
  refine (Lp.coeFn_smul _ _).trans ((he.const_smul (w b)).trans ?_)
  exact Filter.Eventually.of_forall fun q => (X.normalizedLeviValue_radical_levi hφ q.out b u k.val).symm

/-- Every adelic point admits radical-first Iwasawa coordinates. -/
theorem exists_iwasawa_coordinates (g : A) :
    ∃ (u : N) (b : B) (k : D.K), u.val * j b * k.val = g := by
  let := X.hMul
  obtain ⟨p, k, hk, rfl⟩ := X.hK.exists_eq g
  obtain ⟨⟨u, b⟩, rfl⟩ := (coordinates X.p X.iU X.l X.hUR).surjective p
  exact ⟨u, b, ⟨k, hk⟩, congrArg (fun a => a * k) (map_coordinates X.p X.iU X.l X.hUR (u, b)).symm⟩

theorem memLp_leviAt (hφ : X.IsForm φ) (g : A) :
    MemLp (fun q : Q => normalizedLeviValue X.p X.l φ q.out g) 2 ν := by
  obtain ⟨u, b, k, rfl⟩ := X.exists_iwasawa_coordinates g
  exact MemLp.ae_eq (X.leviSection_iwasawa_ae hφ u b k) (Lp.memLp _)

/-- The normalized restriction at an arbitrary adelic argument as a vector
of the canonical Levi quotient. -/
def leviAt (hφ : X.IsForm φ) (g : A) : L² := (X.memLp_leviAt hφ g).toLp _

theorem leviAt_ae (hφ : X.IsForm φ) (g : A) :
    ⇑(X.leviAt hφ g) =ᵐ[ν] fun q : Q => normalizedLeviValue X.p X.l φ q.out g :=
  (X.memLp_leviAt hφ g).coeFn_toLp

theorem leviAt_compact (hφ : X.IsForm φ) (k : D.K) : X.leviAt hφ k.val = X.leviSection hφ k := rfl

/-- In Iwasawa coordinates the section is obtained by the normalized
inducing factor and the canonical unitary action of the Levi. -/
theorem leviAt_iwasawa (hφ : X.IsForm φ) (u : N) (b : B) (k : D.K) :
    X.leviAt hφ (u.val * j b * k.val) = w b • π₀ b (X.leviSection hφ k) := by
  apply Lp.ext
  exact (X.leviAt_ae hφ _).trans (X.leviSection_iwasawa_ae hφ u b k).symm

/-- Radical-first Iwasawa multiplication is a quotient map. -/
theorem isQuotientMap_iwasawa : Topology.IsQuotientMap
    (fun z : (N × B) × D.K => z.1.1.val * j z.1.2 * z.2.val) := by
  let := X.hMul
  let p : AdelicGroupPoints F X.P × D.K → A := fun z => map F X.P G X.p z.1 * z.2.val
  have hp : Continuous p := ((map F X.P G X.p).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hs : Function.Surjective p := by
    intro g
    obtain ⟨x, k, hk, he⟩ := X.hK.exists_eq g
    exact ⟨(x, ⟨k, hk⟩), he⟩
  let e := (coordinates X.p X.iU X.l X.hUR).prodCongr (Homeomorph.refl D.K)
  have he : (fun z : (N × B) × D.K => z.1.1.val * j z.1.2 * z.2.val) = p ∘ e := by
    funext z
    exact congrArg (fun a => a * z.2.val) (map_coordinates X.p X.iU X.l X.hUR z.1).symm
  rw [he]
  exact (X.hK.isClosedMap_mul.isQuotientMap hp hs).comp e.isQuotientMap

private theorem continuous_leviAction : Continuous (fun z : B × L² => π₀ z.1 z.2) := by
  have h := continuous_action_of_isometric_orbits (canonicalL2BoundedRightAction red)
    (norm_canonicalL2RightAction red) (continuous_canonicalL2RightAction_orbit red)
  exact h

private theorem continuous_weighted_action {Y H E T : Type*}
    [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace T] [TopologicalSpace E]
    [SMul ℂ E] [ContinuousSMul ℂ E]
    (a : H → E → E) (c : H → ℂ) (v : T → E) (b : Y → H) (k : Y → T)
    (ha : Continuous (fun z : H × E => a z.1 z.2)) (hc : Continuous c)
    (hv : Continuous v) (hb : Continuous b) (hk : Continuous k) :
    Continuous (fun z => c (b z) • a (b z) (v (k z))) := by
  have h := ha.comp (hb.prodMk (hv.comp hk))
  exact (hc.comp hb).smul h

private theorem continuous_leviProduct (hφ : X.IsForm φ) :
    Continuous (fun z : (N × B) × D.K => w z.1.2 • π₀ z.1.2 (X.leviSection hφ z.2)) := by
  have hw : Continuous w := (continuous_parameterPower _).comp (map F M X.P X.l).continuous
  have hb : Continuous (fun z : (N × B) × D.K => z.1.2) := continuous_snd.comp continuous_fst
  exact continuous_weighted_action (fun m v => π₀ m v) w (X.leviSection hφ)
    (fun z : (N × B) × D.K => z.1.2) Prod.snd X.continuous_leviAction hw
    (X.continuous_leviSection hφ) hb continuous_snd

/-- Continuity in Hilbert norm descends through the Iwasawa quotient map. -/
theorem continuous_leviAt (hφ : X.IsForm φ) : Continuous (X.leviAt hφ) := by
  apply X.isQuotientMap_iwasawa.continuous_iff.mpr
  simp only [Function.comp_def, leviAt_iwasawa]
  exact X.continuous_leviProduct hφ

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
