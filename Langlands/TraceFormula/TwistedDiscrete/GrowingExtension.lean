import Langlands.TraceFormula.TwistedDiscrete.RaySection
import Langlands.TraceFormula.TwistedDiscrete.GrowingBoundaryValues
import Langlands.Analysis.RadialMultiplier

/-! # Pure growing terms and their two radial extensions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant R
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "ct" => constantTerm F i ν ∅
local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "dY" => rankOneBoundaryMeasure hG hi hν hK
local notation "δ" => rankOneDensity hG hi hν

open Langlands.Analysis

/-- A pure minimal constant term with the common normalization of the ray.
There is no square-integrability assumption on the original function. -/
def HasPureRankOneTerm (α : characterLattice T) (Tp v : V T) (k : ℝ) (f : A → ℂ)
    (t : ℂ) (b : Lp ℂ 2 dY) : Prop :=
  LI f ∧ ∀ u : ℝ, 0 < u → ∀ᵐ y ∂dY,
    let x := ω α Tp + ω α v * u
    k • Real.sqrt (δ x) • ct f (z x y) = Complex.exp (t * u) * b y

/-- The Hilbert vector `e` is represented by the extension with interior
coefficient `c` and exterior multiplier `g`. -/
def RepresentsRayExtension (α : characterLattice T) (Tp v : V T) (f : A → ℂ)
    (c : ℂ) (g : ℝ → ℂ) (e : E) : Prop :=
  let φ := rayExtension hG hi D hK hρ α Tp v f c (fun u => g u - c)
  LI φ ∧ (U e : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ

variable {hG hi D hK hρ} {α : characterLattice T} {Tp v : V T} {k : ℝ}
  {f : AdelicGroupPoints F G → ℂ} {e w : Lp ℂ 2 (canonicalMeasure F G)}
  {c t : ℂ} {g g' : ℝ → ℂ} {q : ℝ}

local notation "extn" => rayExtension hG hi D hK hρ α Tp v f
local notation "rep" => RepresentsRayExtension hG hi D hK hρ α Tp v f
local notation "P" => parabolicRationalPeriodization (Standard.parabolicHom i ν ∅)

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem sub_li {a d : A → ℂ} (ha : LI a) (hd : LI d) (c : ℂ) :
    LI (fun x => a x - c * d x) := by
  refine ⟨ha.1.sub (measurable_const.mul hd.1), ?_, ?_⟩
  · intro C hC
    obtain ⟨M₁, h₁⟩ := ha.2.1 C hC
    obtain ⟨M₂, h₂⟩ := hd.2.1 C hC
    refine ⟨M₁ + ‖c‖ * M₂, fun x hx => (norm_sub_le _ _).trans ?_⟩
    rw [norm_mul]
    exact add_le_add (h₁ x hx) (mul_le_mul_of_nonneg_left (h₂ x hx) (norm_nonneg _))
  · intro r hr x
    dsimp only
    rw [ha.2.2 r hr, hd.2.2 r hr]

include hν in
/-- The difference between the second extension and a scalar multiple of
the first belongs to the initial tail, independently of the two multipliers. -/
theorem RepresentsRayExtension.defect (he : rep 1 g e) (hw : rep c g' w)
    (hf : LI f) (hr : Δ = {α}) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    {S : Submodule ℂ E} [CompleteSpace S] (hS : IsCanonicalTruncation hG hi D hK hρ Tp S) :
    w - c • e ∈ Sᗮ := by
  let r := fun u => g u - 1
  let s := fun u => g' u - c
  let φ := raySection hG hi D hK hρ α Tp v f (fun u => s u - c * r u)
  have hs : IsMinimalTailSection hG hi D hK hρ Tp φ := raySection.isMinimal hν hf _
  have hp : P φ = fun x => extn c s x - c * extn 1 r x :=
    funext fun x => (rayExtension.sub_mul hd c r s x).symm
  apply hs.mem_orthogonal hν hr hd hS
  · rw [hp]
    exact sub_li hw.1 he.1 c
  rw [hp, map_sub, map_smul]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hw.2, he.2, Lp.coeFn_smul c (U e)] with x h₁ h₂ h₃
  rw [Pi.sub_apply, h₁, h₃, Pi.smul_apply, h₂]
  rfl

variable {b : Lp ℂ 2 (rankOneBoundaryMeasure hG hi hν hK)}

/-- The radial multiplier acts pointwise on a normalized pure constant term. -/
theorem HasPureRankOneTerm.profile (h : HasPureRankOneTerm hG hi hν D hK α Tp v k f t b)
    (hr : Δ = {α}) (hv : 0 < ω α v) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (he : rep c g e) :
    HasRankOneRayProfile hG hi hν D hK α Tp v k e (fun u => g u • Complex.exp (t * u) • b) := by
  refine ⟨_, he.1, he.2, fun u hu => ?_⟩
  filter_upwards [h.2 u hu, Lp.coeFn_smul (g u) (Complex.exp (t * u) • b),
      Lp.coeFn_smul (Complex.exp (t * u)) b] with y hy h₁ h₂
  dsimp only at hy ⊢
  rw [rayExtension.constantTerm_boundary hν hr hv hd h.1 _ _ hu, add_comm c, sub_add_cancel,
    h₁, Pi.smul_apply, h₂, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hy, mul_smul_comm,
    mul_smul_comm]

/-- The two chosen multipliers give precisely the profiles used by the
Wronskian formula. -/
theorem HasPureRankOneTerm.profiles (h : HasPureRankOneTerm hG hi hν D hK α Tp v k f t b)
    (hr : Δ = {α}) (hv : 0 < ω α v) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (he : rep 1 radialMask e)
    (hw : rep ((q : ℂ) - t ^ 2) (radialMultiplier q t radialMask) w) :
    HasRankOneRayProfile hG hi hν D hK α Tp v k e (radialCutoff t b) ∧
    HasRankOneRayProfile hG hi hν D hK α Tp v k w (radialImage q (radialCutoff t b)) := by
  refine ⟨h.profile hν hr hv hd he, ?_⟩
  rw [funext (radialMultiplier.cutoff_image q t b)]
  exact h.profile hν hr hv hd hw

open Langlands.Global.InfiniteAdelicGroupPoints
variable (hG hi D hK hρ)
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- At fixed finite level, each sufficiently high rank-one ray gives a
polynomial bound for distinct growing rates with a common threshold, provided
the explicit modifications represent weak frame solutions. -/
theorem exists_pureRankOneBound (hr : Δ = {α}) (hmax : IsMaximalCompactSubgroup F G K)
    (V₀ : OpenSubgroup Hf) (hle : finiteLevel V₀ ≤ K) (hV : IsCompact (V₀ : Set Hf))
    {d n : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (hX : let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ a : ℝ, ∀ Tp : V T, (∀ β ∈ Δ, a < eval T β Tp) → ∀ v : V T, (∀ β ∈ Δ, 0 < eval T β v) →
      ∃ (k C : ℝ) (l : ℕ), 0 < k ∧ 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ (I : Type*) [Fintype I] (f : I → A → ℂ) (e w : I → E) (b : I → Lp ℂ 2 dY)
        (t : I → ℂ) (q : ℝ),
        (∀ j, HasPureRankOneTerm hG hi hν D hK α Tp v k (f j) (t j) (b j)) →
        (∀ j, RepresentsRayExtension hG hi D hK hρ α Tp v (f j) 1 radialMask (e j)) →
        (∀ j, RepresentsRayExtension hG hi D hK hρ α Tp v (f j) ((q : ℂ) - t j ^ 2)
          (radialMultiplier q (t j) radialMask) (w j)) →
        (∀ j, HasFrameSecondDerivative hG hs X (e j) (w j)) →
        (∀ j, ∀ g ∈ V₀, π₀ (ofFinite F G g) (e j) = e j) → Function.Injective t →
        (∀ j, b j ≠ 0) → (∀ j, 0 < (t j).re) → (∀ j, ‖t j‖ ≤ r) → q ≤ r ^ 2 →
        (Fintype.card I : ℝ) ≤ 8 * Module.finrank ℂ
          (LinearMap.range (Fintype.linearCombination ℂ b)) + C * r ^ l := by
  obtain ⟨a, ha⟩ := exists_arthurProjectionRay hG hi hν D hK hρ
  obtain ⟨a', ha'⟩ := exists_growingRayPairing hG hi hν D hK hρ hr
  obtain ⟨a'', ha''⟩ := exists_disjointMinimalCutoff hG hi hν D hK hρ hr
  refine ⟨max (max a a') a'', fun Tp hT v hv => ?_⟩
  have hT' (β) (hβ : β ∈ Δ) := (le_max_left _ _).trans_lt (hT β hβ)
  obtain ⟨S, _, hS⟩ := ha Tp (fun β hβ => (le_max_left _ _).trans_lt (hT' β hβ)) v hv
  obtain ⟨k, hk, hp⟩ := ha' Tp (fun β hβ => (le_max_right _ _).trans_lt (hT' β hβ)) v S hS
  have hd := ha'' Tp (fun β hβ => (le_max_right _ _).trans_lt (hT β hβ))
  obtain ⟨C, l, hC, hb⟩ := hS.growingBound hν hmax hle hV hs hX
  have hω := fullWeight_pos_of_simple_pos hG hi hν D hv
    (show α ∈ Δ from hr.symm ▸ Set.mem_singleton α)
  have h0 : IsCanonicalTruncation hG hi D hK hρ Tp (S 0) := by
    simpa only [truncationAlong, zero_smul, add_zero] using (hS.2.1 0 le_rfl).1
  refine ⟨k, C, l, hk, hC, ?_⟩
  intro r hR I _ f e w b t q hf he hw hder
  have hprofiles (j : I) := (hf j).profiles hν hr hω hd (he j) (hw j)
  have hpair := hp e w b t q (fun j => (hprofiles j).1) (fun j => (hprofiles j).2)
  exact hb r hR I _ e w b t q hpair hder
    (fun j => (he j).defect hν (hw j) (hf j).1 hr hd h0)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
