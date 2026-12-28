import Langlands.TraceFormula.TwistedDiscrete.RankOneGradientCriterion

/-! # Detecting the direction and speed of a split gradient -/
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
open scoped Manifold ContDiff
open Langlands.Stabilization.Spectral
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "K∞" => 𝓓.K.comap ιi
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
variable {X : Fin n → smoothModel F 𝓓.d}

section Gradient
variable {fam : StandardParabolicFamily F G} {Q : StandardIndex F G fam.i fam.ν}
  {hK : IsIwasawaCompact (fam.p Q) 𝓓.K}
local notation "P" => fam.P Q
local notation "H" => RealCharacterDual F P

variable {v : RealCharacterDual F (fam.P Q)} {ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ}
  {c : Fin n → ℝ → InfiniteAdelicGroupPoints F G}

/-- A real pairing of the Iwasawa height, viewed as a complex-valued
    function, is smooth on the adeles. -/
theorem isAdelicSmoothFunction_height_pairing (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
    (m : H →ₗ[ℝ] ℝ) : IsAdelicSmoothFunction F G (fun y => (m (hK.height y) : ℂ)) := by
  let := fam.isClosedImmersion_p Q
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G 𝓓.hsmooth
  let : Module.Free ℤ (rationalCharacters P) :=
    ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).1
  let : Module.Finite ℤ (rationalCharacters P) :=
    ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).2
  obtain ⟨z, rfl⟩ := realParameterPairing_surjective F P m
  simp only [← complexParameterPairing_realToComplex]
  refine ⟨(continuous_complexParameterPairing _).comp hK.continuous_height,
    fun b => (isPlotSmooth_iff_contMDiff F G 𝓓.hsmooth _).mpr
      (hK.hasSmoothHeightPairings_of_maximalCompact 𝓓.hsmooth 𝓓.hmax _ b),
    𝓓.K.map (finite F G).toMonoidHom, 𝓓.hmax.isOpen_finite F G 𝓓.K, fun l hl g => ?_⟩
  dsimp only
  rw [hK.height_mul_right g]
  rw [IsMaximalCompactSubgroup.eq_comap_prod F G 𝓓.K 𝓓.hmax]
  change infinite F G (ofFinite F G l) ∈ 𝓓.K.map (infinite F G).toMonoidHom ∧
    finite F G (ofFinite F G l) ∈ 𝓓.K.map (finite F G).toMonoidHom
  rw [infinite_ofFinite, finite_ofFinite]
  exact ⟨one_mem _, hl⟩

/-- Pairing the split gradient with any real height functional at the identity. -/
theorem HasSplitHeightGradient.pairing (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (m : H →ₗ[ℝ] ℝ) :
    ∑ i, (realFlowDeriv (c i) (fun y => ℓ (hK.height y)) 1 : ℂ) *
      deriv (fun s => (m (hK.height (ofInfinite F G (c i s))) : ℂ)) 0 = (m v : ℂ) := by
  let := fam.isClosedImmersion_p Q
  obtain ⟨a, -, hal, hg⟩ := h
  have he := hg 1 _ (isAdelicSmoothFunction_height_pairing (fam := fam) (Q := Q) (𝓓 := 𝓓) hK m)
    (fun z hz y => congrArg (fun w => (m w : ℂ))
      (hK.height_leftInvariant_parabolic (fam.iU Q) (fam.l Q) (fam.isUnipotentRadical Q).1.isUnipotent
        z hz y))
  simp only [adelicFlowPath, one_mul, mul_one, hK.height_map, hal, map_smul, smul_eq_mul] at he
  refine he.trans ?_
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (m v)).ofReal_comp.deriv

/-- A nonzero gradient vector has strictly positive squared speed. -/
theorem HasSplitHeightGradient.pos (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i)) (hv : v ≠ 0) : 0 < ℓ v := by
  have hs := h.squared_speed hc 1
  have hnn : 0 ≤ ℓ v := hs ▸ Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine lt_of_le_of_ne hnn ?_
  intro hz
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp (hs.trans hz.symm)
  obtain ⟨m, hm, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℝ H))
    (show v ∉ (⊥ : Submodule ℝ H) from hv)
  have hzero (i : Fin n) : realFlowDeriv (c i) (fun y => ℓ (hK.height y)) 1 = 0 :=
    sq_eq_zero_iff.mp (hb i (Finset.mem_univ _))
  have hp := h.pairing m
  simp only [hzero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero] at hp
  exact hm (Complex.ofReal_eq_zero.mp hp.symm)

/-- If the flows lie in the norm-one subgroup, their split gradient belongs
    to every linear subspace containing the norm-one heights. -/
theorem HasSplitHeightGradient.mem (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hn : ∀ i t, ofInfinite F G (c i t) ∈ normOneSubgroup F G)
    {W : Submodule ℝ H} (hW : ∀ x ∈ normOneSubgroup F G, hK.height x ∈ W) : v ∈ W := by
  by_contra hv
  obtain ⟨m, hm, hk⟩ := Submodule.exists_le_ker_of_notMem hv
  have hzero (i : Fin n) (t : ℝ) : m (hK.height (ofInfinite F G (c i t))) = 0 :=
    LinearMap.mem_ker.mp (hk (hW _ (hn i t)))
  have hp := h.pairing m
  simp only [hzero, Complex.ofReal_zero, deriv_const', mul_zero, Finset.sum_const_zero] at hp
  exact hm (Complex.ofReal_eq_zero.mp hp.symm)

/-- A nonzero split gradient on the projected frame. The split vector is
    unrestricted in the full parabolic height space. -/
def HasNonzeroSplitGradient (fam : StandardParabolicFamily F G)
    (Q : StandardIndex F G fam.i fam.ν) (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
    (X : Fin n → smoothModel F 𝓓.d) : Prop :=
  ∃ (c : Fin n → ℝ → M) (ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ)
    (v : RealCharacterDual F (fam.P Q)),
    (∀ i, DirectionalFlow 𝓓.hsmooth (Z (X i)) (c i)) ∧ v ≠ 0 ∧
    HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c

/-- A rank-one nonzero split gradient has a positive coroot realization,
    changing the sign of the functional and vector together if necessary. -/
theorem HasNonzeroSplitGradient.positiveCoroot
    (h : HasNonzeroSplitGradient (𝓓 := 𝓓) fam Q hK X)
    (hr : Subsingleton ↥(fam.relativeSimpleRoots Q))
    (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K) :
    HasPositiveCorootGradient (𝓓 := 𝓓) fam Q hK X := by
  obtain ⟨c, m, w, hc, hw, hg⟩ := h
  let b := corootHeight fam Q (fun _ => 1)
  have ha : IsNormOneHeightAxis (𝓓 := 𝓓) fam Q hK b :=
    isNormOneHeightAxis_corootHeight fam Q hK hI hr one_ne_zero
  have hn (i) := (hc i).mem_normOne (normOneTangent_direction 𝓓.hsmooth 𝓓.hG (X i))
  have hmem : w ∈ Submodule.span ℝ ({b} : Set H) := by
    refine hg.mem hn (fun x hx => ?_)
    obtain ⟨t, ht'⟩ := ha x hx
    exact Submodule.mem_span_singleton.mpr ⟨t, ht'.symm⟩
  obtain ⟨r, hrw⟩ := Submodule.mem_span_singleton.mp hmem
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hrw
    exact hw hrw.symm
  let u := |r| / r
  have hu : u ≠ 0 := div_ne_zero (abs_ne_zero.mpr hr0) hr0
  have he : u • w = corootHeight fam Q (fun _ => |r|) := by
    rw [← hrw, smul_smul, show u * r = |r| from div_mul_cancel₀ _ hr0]
    unfold b
    rw [← map_smul]
    congr 1
    ext
    simp
  refine ⟨c, u • m, |r|, hc, abs_pos.mpr hr0, ?_, ?_⟩
  · rw [← he]
    exact (hg.smul u).pos (X := Z ∘ X) hc (smul_ne_zero hu hw)
  · rw [← he]
    exact hg.smul u

end Gradient

omit [NumberField F] in
/-- In relative rank one, every standard parabolic has at most one
    relative simple root. -/
theorem subsingleton_relativeSimpleRoots (fam : StandardParabolicFamily F G)
    {α : characterLattice fam.T} (hr : simpleRelativeRoots fam.i fam.ν = {α})
    (Q : StandardIndex F G fam.i fam.ν) : Subsingleton ↥(fam.relativeSimpleRoots Q) := by
  have he (β : fam.relativeSimpleRoots Q) : β.val = α := by
    have hh := β.property
    simp only [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset] at hh
    exact Set.mem_singleton_iff.mp (hr ▸ hh.1)
  exact ⟨fun a b => Subtype.ext ((he a).trans (he b).symm)⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δ" => simpleRelativeRoots i ν
set_option quotPrecheck false in
local notation "B" => (𝓕).bot
variable
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "hI" => isIwasawaCompact_familyBot 𝓓.hG hi hν hK
set_option quotPrecheck false in
local notation "hLevi" => (∀ Q : StandardIndex F G (𝓕).i (𝓕).ν,
  IsMaximalCompactSubgroup F ((𝓕).M Q)
    (𝓓.K.comap (AdelicGroupPoints.map F ((𝓕).M Q) G ((𝓕).l Q ≫ (𝓕).p Q)).toMonoidHom))

/-- A nonzero split gradient suffices for the rank-one trace criterion. -/
theorem canonicalTraceClass_of_nonzeroSplitGradient
    (hs : InducedFormSmoothStatement) (ha : HeightSectionAutomorphyStatement)
    (hr : Δ = {α}) (hM : hLevi)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (hg : HasNonzeroSplitGradient (𝓓 := 𝓓) (𝓕) B hI X) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  exact canonicalTraceClass_of_positiveCorootGradient (hi := hi) (hν := hν) (hK := hK)
    hs ha hr hM hX (hg.positiveCoroot (subsingleton_relativeSimpleRoots (𝓕) hr B) hI)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
