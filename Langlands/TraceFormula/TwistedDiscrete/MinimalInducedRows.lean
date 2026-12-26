import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryPairing
import Langlands.TraceFormula.TwistedDiscrete.RankOneInducedRows
import Langlands.TraceFormula.Ordinary.InducedCentre
import Langlands.TraceFormula.Ordinary.AnisotropicLevi
import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # The rank-one criterion with continuous sections of normalized induction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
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
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

section Sections

variable {L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] {Y : InducingParabolic 𝓓 L}
  {Γ : Subgroup (AdelicGroupPoints F G)} (R : Y.RealizedAction 1 Γ)

local notation "dm" => Measure.restrict (Measure.haar : Measure (normOneSubgroup F L))
  (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F L) (isDiscrete_rationalNormOneSubgroup F L))
local notation "dY" => Measure.prod dm (compactHaarProbability F G 𝓓.K Y.hK.isCompact)

/-- A boundary class is the norm-one restriction of a continuous normalized section
which is right invariant by the indicated finite level and has the given eigenvalue. -/
def IsBoundaryEigenSection (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) (b : Lp ℂ 2 dY) (s : ℂ) : Prop :=
  ∃ (z : Y.Space) (φ : A → ℂ), Y.IsSection z φ ∧ ⇑b =ᵐ[dY] Y.boundaryRestriction φ ∧
    (∀ k ∈ U, ∀ g, φ (g * ofFinite F G k) = φ g) ∧ SmoothEigenrow hs X R.ρ z s

theorem fixed_of_section {z : Y.Space} {φ : A → ℂ} (h : Y.IsSection z φ)
    {a : A} (ha : ∀ g, φ (g * a) = φ g) : R.ρ a z = z := by
  obtain ⟨x, rfl, hx⟩ := (R.model.graph z φ).mpr h
  have he : R.R.eval ⟨_, R.R.invariant a x x.2⟩ = R.R.eval x := by
    rw [R.R.equivariant]
    apply Subtype.ext
    funext g
    change (R.R.eval x).val (g * a) = (R.R.eval x).val g
    simp only [hx, MonoidHom.one_apply, Circle.coe_one, ha]
  have h' := congrArg Subtype.val (R.R.injective he)
  change characterTwist R.ρ 1 a x.val = x.val at h'
  simpa [characterTwist_apply] using h'

variable {R} {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- A common scalar normalization realizes the entire boundary Gram matrix. -/
theorem boundarySection_gram {I : Type} {b : I → Lp ℂ 2 dY} {s : I → ℂ}
    (h : ∀ j, IsBoundaryEigenSection R hs X U (b j) (s j)) :
    ∃ z : I → Y.Space, (∀ j, SmoothEigenrow hs X R.ρ (z j) (s j)) ∧
      (∀ j, ∀ k ∈ U, R.ρ (ofFinite F G k) (z j) = z j) ∧
      (∀ j l, ⟪b j, b l⟫_ℂ = ⟪z j, z l⟫_ℂ) := by
  unfold IsBoundaryEigenSection at h
  choose z φ hφ hb hu he using h
  obtain ⟨C, hC, hpair⟩ := Y.exists_boundaryPairing
  let a : ℝ := (Real.sqrt C)⁻¹
  refine ⟨fun j => (a : ℂ) • z j, fun j =>
    (smoothEigenblock hs X R.ρ (s j)).smul_mem _ (he j), ?_, ?_⟩
  · intro j k hk
    rw [map_smul, fixed_of_section R (hφ j) (hu j k hk)]
  · intro j l
    have ha : a * a * C = 1 := by
      rw [show a * a = (Real.sqrt C * Real.sqrt C)⁻¹ by simp [a], Real.mul_self_sqrt hC.le,
        inv_mul_cancel₀ hC.ne']
    dsimp only
    erw [inner_smul_left (z j) ((a : ℂ) • z l) (a : ℂ), inner_smul_right (z j) (z l) (a : ℂ),
      hpair (hφ j) (hφ l) (hb j) (hb l),
      Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ha, Complex.ofReal_one, one_mul]

end Sections

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T} {X : Fin n → smoothModel F 𝓓.d}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "M₀" => (𝓕).M (𝓕).bot
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Δ" => simpleRelativeRoots i ν
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic 𝓓.hG
local notation "B" => Lp ℂ 2 (rankOneBoundaryMeasure 𝓓.hG hi hν hK)
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "Q" => NormOneRationalQuotient F G
local notation "P" => canonicalNormOnePullback 𝓓.hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)

/-- In relative rank one, continuous eigen-sections over the minimal standard Levi
suffice for discrete trace class. Compactness of the Levi quotient gives the required
Hilbert–Schmidt tests, independently of the chosen action realization. -/
theorem canonicalTraceClass_of_minimalSections (hr : Δ = {α})
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    {Kinf : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
    (hX : AdaptedFrame 𝓓.hsmooth Kinf X J)
    (hKinf : IsCompact (Kinf : Set (InfiniteAdelicGroupPoints F G)))
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (I : Type) (e : I → E) (f : I → A → ℂ) (s r : I → ℝ) (b : I → B),
        (∀ β ∈ Δ, 0 < eval T β v) ∧ Orthonormal ℂ e ∧
        fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ (Cusp)ᗮ ≤
          (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
        (∀ j, e j ∈ discreteEigenblock 𝓓.hsmooth (normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X) π₀ U (s j)) ∧
        (∀ j, LI (f j)) ∧ (∀ j, (P (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (f j)) ∧
        (∀ j, HasRankOneBoundaryValue 𝓓.hG hi hν D hK α T₀ v (f j) (r j) (b j)) ∧
        ∃ d₀ : ℝ, (∀ j, r j ≤ d₀) ∧ ∀ j, IsBoundaryEigenSection R 𝓓.hsmooth
          (normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X) U (b j) ((s j + r j ^ 2 : ℝ) : ℂ)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  have hM := Y.r.isCompatible.levi.isConnectedReductive
  let : CompactSpace (NormOneRationalQuotient F M₀) := (𝓕).compactSpace_normOneRationalQuotient_bot
  have hc := (canonicalNormOneQuotientHomeomorph F M₀ hM).compactSpace
  apply canonicalTraceClass_of_rankOneInducedRows (hi := hi) (hν := hν) (D := D) (hK := hK)
    R.right.norm R.right.continuous (Ordinary.induced_centre R)
    (Ordinary.inducingTests_of_compact Y R.right hc) hr 𝓓.hmax hX hKinf
  intro U hU hUK
  obtain ⟨T₀, v, I, e, f, s, r, b, hv, ho, hd, he, hf, hp, hb, d₀, hr', hsec⟩ := h U hU hUK
  obtain ⟨z, hz, hu, hg⟩ := boundarySection_gram (b := b) hsec
  exact ⟨T₀, v, I, e, f, s, r, b, hv, ho, hd, he, hf, hp, hb, z, d₀, hr', hz, hu, hg⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
