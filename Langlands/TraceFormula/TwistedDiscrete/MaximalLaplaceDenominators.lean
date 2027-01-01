import Langlands.TraceFormula.TwistedDiscrete.MaximalExponentCount
import Langlands.Analysis.JointLaplaceCount

/-! # Common Laplace denominators on the zero-height slice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace Langlands.Archimedean
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi
/-- A translation and a nonzero scalar multiple preserve the rates and do not
increase any of their polynomial degree bounds. -/
theorem IsRateExpansion.translate {u v : ℝ → ℂ} {s : Finset ℂ} {p : ℂ → Polynomial ℂ}
    (h : IsRateExpansion u s p) {a : ℂ} (ha : a ≠ 0) (b : ℝ)
    (he : ∀ t : ℝ, v t = a * u (t + b)) :
    ∃ q, IsRateExpansion v s q ∧ ∀ z, (q z).natDegree ≤ (p z).natDegree := by
  let q (z : ℂ) := Polynomial.C (a * Complex.exp (b * z)) * Polynomial.taylor (b : ℂ) (p z)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero ha (Complex.exp_ne_zero _)))
      ((Polynomial.taylor_eq_zero _ _).not.mpr (h.1 z hz))
  · intro t
    rw [he, h.2, expPolynomial, expPolynomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval,
      Complex.ofReal_add, id_eq, add_mul, Complex.exp_add]
    ring
  · intro z
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_taylor _ _)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
open Langlands.QuotientIntegration

variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
  (hK : IsIwasawaCompact (fam.p Q) 𝓓.K) (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
local notation "B" => (fam.relativeSimpleRoots Q → ℝ)
local notation "δ" => fam.relativeSplitCoordinateDensity Q
local notation "zQ" => fam.relativeSplitAdelicPoint Q

include hI in
/-- After taking the canonical norm-one projection and subtracting its relative
height, the base point has parabolic height zero. The original profile is a
translated and rescaled profile at this point. -/
theorem RepresentsEigenrow.profile_at_height_zero [Unique (fam.relativeSimpleRoots Q)]
    {x : E} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (hf : RepresentsEigenrow 𝓓 X U x s f) (g : A) :
    let ψ := fam.constantTerm Q (evaluate F G f.val)
    ∃ (y : A) (a : ℂ) (b : ℝ), hK.height y = 0 ∧ a ≠ 0 ∧
      ∀ t : ℝ, corootLineProfile fam Q ψ g t = a * corootLineProfile fam Q ψ y (t + b) := by
  let φ := evaluate F G f.val
  let ψ := fam.constantTerm Q φ
  let g₀ := normOneEnd 𝓓.hG g
  have hp : g₀ ∈ normOneSubgroup F G := (canonicalNormOneProjection 𝓓.hG g).property
  let v := fam.weightCoordinate Q (fam.minimalHeight hI g₀)
  let y := zQ (-v) * g₀
  have hy : hK.height y = 0 := by
    have hv := corootHeight_normOne fam Q hK hI g₀ hp
    have hl : characterLog F (fam.P Q) (fam.relativeParabolicSplitPoint Q
        ((fam.relativeSplitCoordinatesEquiv Q).symm (-v))) = corootHeight fam Q (-v) :=
      fam.characterLog_relativeParabolicSplitPoint Q _
    unfold y
    let := fam.isClosedImmersion_p Q
    rw [← fam.map_relativeParabolicSplitPoint, hK.height_map_mul, hl, map_neg, ← hv]
    exact neg_add_cancel _
  have hψ (w : A) : ψ (w * g) = ψ (w * g₀) := by
    obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection 𝓓.hG g
    have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G a.property)
    have hm : a.val ∈ canonicalRationalSubgroup F G :=
      (le_sup_left : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G) a.property
    have hφ : (fun x => φ (x * a.val)) = φ := by
      funext x
      rw [hc x]
      exact hf.2.1 a.val hm x
    have he : g₀ * a.val = g := (hc _).trans ha.symm
    exact ((congrArg (fun u => fam.constantTerm Q u (w * g₀)) hφ.symm).trans
      ((fam.constantTerm_mul_right Q φ a.val (w * g₀)).trans
        (congrArg ψ ((mul_assoc w g₀ a.val).trans (congrArg (w * ·) he))))).symm
  have hne : (Real.sqrt (δ v).toReal : ℂ) ≠ 0 := by
    rw [sqrt_relativeSplitCoordinateDensity, parameterPower]
    exact Complex.exp_ne_zero _
  refine ⟨y, (Real.sqrt (δ v).toReal : ℂ)⁻¹, v default, hy, inv_ne_zero hne, ?_⟩
  intro t
  let u : B := fun _ => t
  have hu : (fun _ : fam.relativeSimpleRoots Q => t + v default) = u + v := by
    funext i
    exact congrArg (t + ·) (congrArg v (Subsingleton.elim _ i))
  have he : zQ (u + v) * y = zQ u * g₀ := by
    rw [show y = zQ (-v) * g₀ from rfl, ← mul_assoc, ← fam.relativeSplitAdelicPoint_add,
      add_neg_cancel_right]
  change Real.sqrt (δ u).toReal • ψ (zQ u * g) = _ * corootLineProfile fam Q ψ y _
  rw [corootLineProfile, hu, he, hψ, relative_density_add, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_mul]
  field_simp

/-- Profiles on the zero-height slice from all represented discrete rows in
the window, without any condition on subfaces. -/
def heightZeroProfiles (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (Q : Langlands.Global.StandardIndex F G fam.i fam.ν) (hK : IsIwasawaCompact (fam.p Q) D.K)
    (X : Fin n → smoothModel F D.d) (U : OpenSubgroup Hf) (R : ℝ) : Set (ℝ → ℂ) :=
  let π := canonicalL2RightAction F G centralSplitTorusCharacter D.hG
  let H := normOneTangent D.hsmooth D.hG ∘ X
  {u | ∃ (s : ℝ) (x : E) (f : FinitePlotSmoothRationalFunctions F G) (g : A),
    ‖(s : ℂ)‖ ≤ R ∧ x ∈ discreteEigenblock D.hsmooth H π U s ∧ RepresentsEigenrow D X U x s f ∧
    hK.height g = 0 ∧ u = corootLineProfile fam Q (fam.constantTerm Q (evaluate F G f.val)) g}

/-- One denominator per window, with polynomial control of its logarithmic growth. -/
def HasHeightZeroDenominators (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (Q : Langlands.Global.StandardIndex F G fam.i fam.ν) (X : Fin n → smoothModel F D.d)
    (U : OpenSubgroup Hf) : Prop :=
  ∀ hK : IsIwasawaCompact (fam.p Q) D.K, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    HasLaplaceDenominator (heightZeroProfiles D fam Q hK X U R) (C * R ^ k)

include hI in
/-- Jensen counting on the zero-height slice and translation to every point. -/
theorem HasHeightZeroDenominators.exponents [Unique (fam.relativeSimpleRoots Q)]
    (hM : ∀ Q : Langlands.Global.StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    (hm : HasHeightZeroDenominators 𝓓 fam Q X U) : HasJointExponentBound 𝓓 fam Q X U := by
  let hK := fam.isIwasawaCompact_index hI Q
  obtain ⟨C, k, hC, h⟩ := hm hK
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 2, k, div_nonneg hC hlog.le, fun R hR => ?_⟩
  obtain ⟨S, d, hd, hS⟩ := (h R hR).count
  refine ⟨S, d, hd.trans_eq (by ring), fun s x f hs hx hf g => ?_⟩
  obtain ⟨y, a, b, hy, ha, he⟩ := hf.profile_at_height_zero fam Q hK hI g
  obtain ⟨r, p, hp⟩ := hf.rateExpansion fam Q hI hM y
  have hbound := hS _ ⟨s, x, f, y, hs, hx, hf, hy, rfl⟩ r p hp.2
  obtain ⟨q, hq, hdeg⟩ := hp.translate ha b he
  refine ⟨r, q, hq, fun z hz => ?_⟩
  obtain ⟨hzS, hle⟩ := hbound z hz (hp.1 z hz)
  exact ⟨hzS, (hdeg z).trans hle⟩

/-- The denominator estimate on maximal zero-height slices suffices for
the global discrete trace estimate under the radial and truncation inputs. -/
theorem canonicalTraceClass_of_heightZeroDenominators
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (hI : MaximalCutoffIntegrabilityStatement) (hir : InducingRadialStatement)
    (hr : CorootRadialStatement) (hgrid : MaximalHeightGridStatement)
    (hm : ∀ {H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
      {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} [Mono j.hom.hom.left]
      {ν' : cocharacterLattice S} (hj : IsMaximalSplitTorus j) (hν' : IsGenericCocharacter j ν')
      (D : InductionData F H) {m : ℕ} {Y : Fin m → smoothModel F D.d} {I : Finset (Fin m)},
      IsMaximalFaceCompact hj hν' D → IsCorootCountingFrame D Y I →
      2 ≤ (simpleRelativeRoots j ν').ncard →
      ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F H)}, finiteLevel U ≤ D.K →
        IsCompact (U : Set (FiniteAdelicGroupPoints F H)) → ∀ α ∈ simpleRelativeRoots j ν',
          let f := StandardParabolicFamily.ofMaximalSplitTorus D.hG j hj ν' hν'
          HasHeightZeroDenominators D f (f.omitSimpleRoot α) Y U) :
    CanonicalDiscreteTraceClass hG := by
  refine canonicalTraceClass_of_maximal_modes hG hi hν hs hb hc hI hir hr hgrid ?_
  intro H _ _ _ S j _ ν' hj hν' D m Y I hK hY hcard U hle hU α ha
  let f := StandardParabolicFamily.ofMaximalSplitTorus D.hG j hj ν' hν'
  let R := f.relativeSimpleRoots (f.omitSimpleRoot α)
  have he : R = {α} := by
    ext β
    simp only [R, StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter,
      mem_simpleFinset, StandardParabolicFamily.omitSimpleRoot, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_singleton]
    change (β ∈ simpleRelativeRoots j ν' ∧ ¬(β ∈ simpleRelativeRoots j ν' ∧ β ≠ α)) ↔ β = α
    constructor
    · rintro ⟨hβ, hn⟩
      by_contra hne
      exact hn ⟨hβ, hne⟩
    · rintro rfl
      exact ⟨ha, fun h => h.2 rfl⟩
  let : Unique (↥R) :=
    ⟨⟨⟨α, he.symm ▸ Finset.mem_singleton_self α⟩⟩, fun i =>
      Subtype.ext (Finset.mem_singleton.mp (he ▸ i.property))⟩
  have hbot := isIwasawaCompact_familyBot D.hG hj hν' hK.1
  have hm' := hm hj hν' D hK hY hcard hle hU α ha
  exact HasJointExponentBound.modes f (f.omitSimpleRoot α)
    (hm'.exponents f _ hbot hK.2.2.2)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
