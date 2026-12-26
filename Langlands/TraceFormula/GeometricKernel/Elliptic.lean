import Langlands.TraceFormula.GeometricKernel.FixedExpansion
import Langlands.TraceFormula.TwistedParabolic.RankOneGamma
import Langlands.Global.ArthurTruncationCuspidal

/-! # Coarse classes avoiding proper twisted parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces TwistedParabolic.OrbitCones

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G

namespace GeometricKernel.Adelic

/-- The sum over rational elements of the selected set, without truncation. -/
def classSum (hG : IsConnectedReductive G) (θ : G ≅ G) (ω : A →* Circle)
    (s : Set A) (f : A → ℂ) (x : A) : ℂ :=
  rationalSum Γ (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x x 1

/-- Evaluation on the chosen representatives of the canonical quotient. -/
def quotientClassSum (hG : IsConnectedReductive G) (θ : G ≅ G) (ω : A →* Circle)
    (s : Set A) (f : A → ℂ) (q : Q) : ℂ :=
  classSum hG θ ω s f q.out

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T} (hG : IsConnectedReductive G)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

include hG hi hν in
omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] [IsAffine G.X.left] in
theorem parabolic_full : parabolic i ν (simpleRelativeRoots i ν) = Γ := by
  refine le_antisymm (parabolic_le_rational _ _ _) fun a ha => ?_
  have h : (⟨a,ha⟩ : Γ) ∈ parabolicRationalSubgroup F
      (Standard.parabolicHom i ν (simpleRelativeRoots i ν)) := by
    rw [parabolicRationalSubgroup_full_eq_top hG hi hν]
    trivial
  exact h

include hi hν in
omit [IsAffine G.X.left] [Mono i.hom.hom.left] in
theorem kernel_full (θ : G ≅ G) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (x : A) :
    kernel i ν hG (simpleRelativeRoots i ν) θ ω f s x x = classSum hG θ ω s f x := by
  let V := radical i ν (simpleRelativeRoots i ν)
  have hV : V = ⊥ := (Standard.isRepresentedBy_unipotentHom i ν _).2.trans
    (standardUnipotent_simple_eq_bot i ν)
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G V : Set A) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν _)
  have hone (v : AdelicSubgroupPoints.adelicPoints F G V) : (v : A) = 1 := by
    rcases v with ⟨v,hv⟩
    change v ∈ V.carrier _ at hv
    rw [hV] at hv
    exact hv
  let : Subsingleton (AdelicSubgroupPoints.adelicPoints F G V) :=
    ⟨fun x y => Subtype.ext ((hone x).trans (hone y).symm)⟩
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V) := by
    apply isCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (LeftCosetSpace.mk_surjective _)]
    exact isCompact_range (LeftCosetSpace.continuous_mk _)
  let : IsProbabilityMeasure (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V) :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V
  change (∫ q, rationalSum (parabolic i ν (simpleRelativeRoots i ν))
    (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x x
    (q.out : AdelicSubgroupPoints.adelicPoints F G V).val
    ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V) = _
  simp only [hone, parabolic_full hG hi hν, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul, classSum]

omit [IsAffine G.X.left] [Mono i.hom.hom.left] in
theorem kernel_eq_zero_of_disjoint (J : Set (characterLattice T))
    (θ : G ≅ G) (ω : A →* Circle) (f : A → ℂ) {s : Set A}
    (he : Disjoint s (parabolic i ν J : Set A)) (x y : A) :
    kernel i ν hG J θ ω f s x y = 0 := by
  have h (d : parabolic i ν J) : d.val ∉ s := fun hd => Set.disjoint_left.mp he hd d.property
  simp [kernel, parabolicKernel, quotientSum, rationalSum, Set.indicator_of_notMem, h]

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

/-- Ellipticity of a selection relative to the standard twisted parabolics. -/
def IsEllipticSelection (s : Set A) : Prop :=
  ∀ I : Index b.perm, I ≠ Set.univ → Disjoint s (parabolic D.i D.ν (roots b.perm I) : Set A)

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)
  {ω : AdelicGroupPoints F G →* Circle} {s : Set (AdelicGroupPoints F G)}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)
  (he : D.IsEllipticSelection b s)

local notation "k₀" => GeometricKernel.Adelic.diagonal D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

include hθ hb hω hωΓ hωZ hs he

set_option maxHeartbeats 900000 in
theorem diagonal_elliptic (f : tests F G) (t : V D.torus) (x : A) :
    k₀ t ω f.val s x = classSum D.reductive θ ω s f.val x := by
  let := indices D.reductive D.maximal b.perm
  unfold GeometricKernel.Adelic.diagonal modifiedDiagonal
  rw [Finset.sum_eq_single Set.univ]
  · obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
    have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ
      f.property.1.1 f.property.2.1 hr htw Set.univ
    have hp : parabolic D.i D.ν (roots b.perm Set.univ) = Γ := by
      rw [roots_top, parabolic_full D.reductive D.maximal D.generic]
    have hv (a : Γ) := hk a.val (hp.symm ▸ a.property) x
    have hdim : exponent b.perm Set.univ = 0 := by simp [exponent]
    simp only [hdim, pow_zero, one_mul, parabolicDiagonal, RankOne.tauHat_univ,
      Int.cast_one, hv]
    rw [roots_top, kernel_full D.reductive D.maximal D.generic,
      parabolic_full D.reductive D.maximal D.generic]
    let q₀ : LeftCosetSpace ((Γ).subgroupOf Γ) := LeftCosetSpace.mk _ 1
    apply tsum_eq_single q₀
    intro q hq
    exfalso
    apply hq
    induction q using Quotient.inductionOn with
    | h q =>
      apply Quotient.sound
      change QuotientGroup.rightRel ((Γ).subgroupOf Γ) q 1
      rw [QuotientGroup.rightRel_apply]
      exact (1 * q⁻¹ : Γ).property
  · intro I _ hI
    simp only [parabolicDiagonal, kernel_eq_zero_of_disjoint D.reductive _ θ ω f.val (he I hI),
      mul_zero, tsum_zero]
  · simp

theorem quotientClassSum_mk (f : tests F G) (x : A) :
    quotientClassSum D.reductive θ ω s f.val (LeftCosetSpace.mk (canonicalRationalSubgroup F G) x) =
      classSum D.reductive θ ω s f.val x := by
  unfold quotientClassSum
  rw [← D.diagonal_elliptic b hθ hb hω hωΓ hωZ hs he f 0,
    ← D.diagonal_elliptic b hθ hb hω hωΓ hωZ hs he f 0 x]
  exact D.quotientDiagonal_mk b hθ hb hω hωΓ hωZ hs f 0 x

theorem integrated_elliptic (f : tests F G) (t : V D.torus) :
    Integrable (quotientClassSum D.reductive θ ω s f.val) dm ∧
    D.integrated b ω s f.val t = ∫ q, quotientClassSum D.reductive θ ω s f.val q ∂dm := by
  have h : quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
      t ω f.val s = quotientClassSum D.reductive θ ω s f.val :=
    funext fun q => D.diagonal_elliptic b hθ hb hω hωΓ hωZ hs he f t q.out
  rw [integrated, ← h]
  exact ⟨(D.integrated_polynomial b hθ hb hω hωΓ hωZ hs f).1 t, rfl⟩

end Ordinary.Truncation.Data
end Langlands.TraceFormula
