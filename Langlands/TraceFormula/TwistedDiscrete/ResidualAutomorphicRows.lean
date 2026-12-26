import Langlands.TraceFormula.TwistedDiscrete.ResidualJointBlocks
import Langlands.TraceFormula.TwistedDiscrete.MinimalInducedRows
import Langlands.Global.AdelicL2FiniteVectorRealizationProof

/-! # Automorphic representatives and the individual rank-one boundary problem -/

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
open Langlands.Archimedean Langlands.Archimedean.SmoothVectorEnveloping
open scoped Manifold ContDiff TensorProduct
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "K∞" => 𝓓.K.comap ιi
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "P" => canonicalNormOnePullback 𝓓.hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)

/-- The element acting by the identity minus the sum of the squares of the
indicated directions. -/
def ellipticElement (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d) :
    AdelicEnvelopingAlgebra F G hs := 1 - signedSquares hs X ∅

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
theorem ellipticElement_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (π : M →* (V →L[ℂ] V)) (hc : AdelicDifferentialCommutator F G hs) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup I∞ (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    ∀ x : Langlands.Archimedean.smoothVectors I∞ π,
      (envelopingAction π hc (ellipticElement hs X) x).val = ellipticVector hs X π x := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I∞ (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  intro x
  simp only [ellipticElement, signedSquares, Finset.sum_empty, smul_zero, sub_zero,
    map_sub, map_one, map_sum, pow_two, map_mul, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum,
    envelopingAction_ι_tmul, one_smul, ellipticVector]

/-- A representative on the adelic group, with the prescribed level and the
elliptic equation in the actual enveloping action on functions. -/
def RepresentsEigenrow (𝓓 : InductionData F G) (X : Fin n → smoothModel F 𝓓.d)
    (U : OpenSubgroup Hf) (x : E) (s : ℝ) (f : S) : Prop :=
  let φ := evaluate F G f.val
  IsAutomorphicFunctionOn F G 𝓓.hsmooth 𝓓.hcalc (AdelicGroupPoints.rationalSubgroup F G)
      (𝓓.K.comap ιi) 𝓓.rho φ ∧
  IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ ∧
  ((x : CanonicalQuotient F G → ℂ) =ᵐ[canonicalMeasure F G] fun q => φ q.out) ∧
  (∀ u ∈ U, ∀ g, φ (g * ofFinite F G u) = φ g) ∧
  actualAdelicEnvelopingAction F G 𝓓.hsmooth (ellipticElement 𝓓.hsmooth (normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X)) f = (s : ℂ) • f

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {s : ℝ} {x : Lp ℂ 2 (canonicalMeasure F G)}

/-- The finite-vector realization respects the elliptic eigenvalue and the
specific finite level of a joint block. -/
theorem exists_representative_of_joint {W : Submodule ℂ E}
    (hW : IsIrreducibleSubrepresentation π₀ W)
    (hx : x ∈ jointFiniteBlock 𝓓.hG 𝓓.hsmooth X 𝓓.K U W s) :
    ∃ f : S, RepresentsEigenrow 𝓓 X U x s f := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G 𝓓.hsmooth
  let := smoothLieGroup F G 𝓓.hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F 𝓓.d) (minSmoothness ℝ 3) M :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨j, -, hrep, -, hfin, henv⟩ := adelicL2FiniteVectorRealization F G 𝓓.hG 𝓓.K 𝓓.hmax
    𝓓.rho 𝓓.hrho 𝓓.hsmooth W hW
  let w : (W ⊓ canonicalL2FiniteSubmodule 𝓓.hG 𝓓.K : Submodule ℂ E) := ⟨x, hx.1⟩
  obtain ⟨ha, hi, he⟩ := hrep w
  refine ⟨j w, ha, hi, he, ?_, ?_⟩
  · intro u hu g
    obtain ⟨y, hy, hfy⟩ := hfin u w
    have hw : y = w := Subtype.ext (hy.trans (hx.2.1.2 (ofFinite F G u) ⟨u, hu, rfl⟩))
    rw [hw] at hfy
    exact congrArg (fun v : S => evaluate F G v.val g) hfy.symm
  let σ := (canonicalL2BoundedRightAction 𝓓.hG).comp ιi
  obtain ⟨w', hw', y, hy, hfy⟩ := henv (ellipticElement 𝓓.hsmooth (Z ∘ X)) w
  have hw : (w : E) ∈ smoothDomain 𝓓.hsmooth σ := hw' ▸ w'.property
  have hrow : SmoothEigenrow 𝓓.hsmooth (Z ∘ X) π₀ w.val (s : ℂ) := hx.2.2
  have hstrong : ellipticVector 𝓓.hsmooth (Z ∘ X) σ w.val = (s : ℂ) • w.val := by
    refine ext_inner_right ℂ fun v => ?_
    have hp := (ellipticValue_row (Z ∘ X) (π := σ) (norm_canonicalL2RightAction 𝓓.hG)
      (LinearIsometry.id : E →ₗᵢ[ℂ] E) (fun _ _ => rfl) hw v).2
    change ellipticValue 𝓓.hsmooth (Z ∘ X) (twistedOrbit π₀ 1 w.val v) =
      inner ℂ (ellipticVector 𝓓.hsmooth (Z ∘ X) σ w.val) v at hp
    rw [← hp, hrow.2 v, inner_smul_left, Complex.conj_ofReal]
  have heq : y = (s : ℂ) • w := by
    apply Subtype.ext
    refine hy.trans ?_
    rw [ellipticElement_apply, hw']
    exact hstrong
  rw [← hfy, heq, map_smul]

/-- Pass to the Haar-normalized norm-one quotient without altering the function. -/
theorem RepresentsEigenrow.restrict {f : S} (h : RepresentsEigenrow 𝓓 X U x s f) :
    LI (evaluate F G f.val) ∧
      (P x : Q → ℂ) =ᵐ[m] normOneRationalRestriction (evaluate F G f.val) := by
  let φ := evaluate F G f.val
  have hc : Continuous φ := h.1.2.1.1
  refine ⟨⟨hc.measurable, fun C hC => ?_, h.1.1⟩, ?_⟩
  · obtain ⟨c, hc'⟩ := (hC.image hc.norm).bddAbove
    exact ⟨c, fun a ha => hc' ⟨a, ha, rfl⟩⟩
  refine (canonicalNormOnePullback_ae 𝓓.hG x).trans ?_
  refine ((measurePreserving_canonicalNormOneQuotientHomeomorph F G 𝓓.hG).quasiMeasurePreserving.ae_eq_comp
    h.2.2.1).trans ?_
  filter_upwards with q
  change φ ((canonicalNormOneQuotientHomeomorph F G 𝓓.hG) q).out = φ q.out.val
  have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F G) q.out = q := Quotient.out_eq q
  conv_lhs => rw [← hq]
  rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
  exact out_mk_eq h.2.1 q.out.val

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "M₀" => (𝓕).M (𝓕).bot
local notation "Δ" => simpleRelativeRoots i ν
local notation "B" => Lp ℂ 2 (rankOneBoundaryMeasure 𝓓.hG hi hν hK)

/-- A common positive ray and upper exponent bound suffice. The boundary identities
are required only for individual unit eigenforms in irreducible residual copies. -/
theorem canonicalTraceClass_of_rankOneForms (hr : Δ = {α})
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (d₀ : ℝ), (∀ β ∈ Δ, 0 < eval T β v) ∧
      ∀ W : Submodule ℂ E, W ≤ residualPart 𝓓.hG → IsIrreducibleSubrepresentation π₀ W →
      ∀ x ∈ W, ‖x‖ = 1 → ∀ s : ℝ, 1 ≤ s → ∀ f : S, RepresentsEigenrow 𝓓 X U x s f →
        ∃ (r : ℝ) (b : B), r ≤ d₀ ∧
          HasRankOneBoundaryValue 𝓓.hG hi hν D hK α T₀ v (evaluate F G f.val) r b ∧
          IsBoundaryEigenSection R 𝓓.hsmooth (Z ∘ X) U b ((s + r ^ 2 : ℝ) : ℂ)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  obtain ⟨𝓑, hB, ho, hd⟩ := exists_residualSummands 𝓓.hG
  refine canonicalTraceClass_of_minimalSections (hi := hi) (hν := hν) (D := D) (hK := hK) hr Y R hX
    𝓓.hmax.isMaximalCompact_comap_ofInfinite.1 ?_
  intro U hU hUK
  obtain ⟨T₀, v, d₀, hv, hform⟩ := h U hU hUK
  obtain ⟨I, e, s, p, he, hspan, hj⟩ := exists_jointFiniteBasis 𝓓.hG 𝓓.hmax hX hU 𝓑
    (fun W hW => (hB W hW).1) ho hd
  have hW (j : I) := hB (p j).val (p j).property
  choose f hf using fun j : I => exists_representative_of_joint (𝓓 := 𝓓) (X := X) (U := U) (s := s j) (x := e j) (W := (p j).val) (hW j).1 (hj j).2
  choose r b hbound hval hsec using fun j : I => hform (p j).val (hW j).2 (hW j).1 (e j)
    (hj j).2.1.1 (he.norm_eq_one j) (s j) (hj j).1 (f j) (hf j)
  exact ⟨T₀, v, I, e, fun j => evaluate F G (f j).val, s, r, b, hv, he, hspan,
    fun j => (hj j).2.2, fun j => (hf j).restrict.1, fun j => (hf j).restrict.2,
    hval, d₀, hbound, hsec⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
