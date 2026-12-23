import Langlands.TraceFormula.GeometricKernel.RelativeLevi
import Langlands.TraceFormula.GeometricKernel.RadicalCovariance
import Langlands.Global.AdelicIntrinsicParabolicHalfModulus

/-! # Radical modulus under a simultaneous translation of the two kernel variables -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Global HaarModulus

section

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  (N : Subgroup A) (hN : IsClosed (N : Set A))

/-- Complex scalar for the inverse conjugation substitution on the radical. -/
def radicalFactor (a : Subgroup.normalizer (N : Set A)) : ℂ :=
  (((closedNormalizerCharacter N hN a : ℝ≥0) : ℝ) : ℂ)

variable [MeasurableSpace A] [BorelSpace A]

theorem integral_radicalFactor (a : Subgroup.normalizer (N : Set A))
    (dn : Measure N) [dn.IsHaarMeasure] [dn.Regular] (g : N → ℂ) :
    (∫ n, g ((normalizerConj N a).symm n) ∂dn) = radicalFactor N hN a * ∫ n, g n ∂dn := by
  let := hN.locallyCompactSpace
  let c := normalizerConj N a
  have hc : mulEquivHaarChar c = (closedNormalizerCharacter N hN a : ℝ≥0) :=
    Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
      N hN a (ContinuousMulEquiv.refl N) c (fun _ => rfl)
  let e := c.toHomeomorph.toMeasurableEquiv
  change (∫ n, g (e.symm n) ∂dn) = _
  rw [← integral_map_equiv e.symm, e.map_symm]
  change (∫ n, g n ∂(dn.comap c)) = _
  rw [← mulEquivHaarChar_smul_eq_comap dn c, integral_smul_nnreal_measure, hc,
    NNReal.smul_def, Complex.real_smul]
  rfl

theorem classRow_normalizer (θ : A ≃* A) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (dn : Measure N) [dn.IsHaarMeasure] [dn.Regular] {M : Subgroup A} (m : M)
    (a : Subgroup.normalizer (N : Set A)) (hθ : θ a.val = a.val) (hω : ω a.val = 1)
    (hm : Commute m.val a.val) (x y : A) :
    (∫ n : N, classRow θ ω f s (a.val * x) (a.val * y) m n ∂dn) =
      radicalFactor N hN a * ∫ n : N, classRow θ ω f s x y m n ∂dn := by
  rw [← integral_radicalFactor]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  by_cases hs : m.val ∈ s
  · have he : (a.val * x)⁻¹ * n.val⁻¹ * m.val * θ (a.val * y) =
        x⁻¹ * ((normalizerConj N a).symm n).val⁻¹ * m.val * θ y := by
      rw [map_mul, hθ, ← mul_assoc, mul_assoc _ m.val a.val, hm.eq, normalizerConj_symm_apply]
      group
    simp only [classRow, Set.indicator_of_mem hs, he, map_mul ω, hω, one_mul]
  · simp only [classRow, Set.indicator_of_notMem hs]

end

namespace Adelic

open AdelicGroupPoints AdelicSubgroupPoints TwistedParabolic RestrictionSplitCentre
open scoped ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "A" => AdelicGroupPoints F G
local notation "R" => roots b.perm
local notation "τ" => adelicPointsIso F θ
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "j₀" => connectedIndex b
local notation "N" => fun I => unipotent i ν (R I)
local notation "P" => fun I => StandardParabolicFamily.P fam₀ (j₀ I)
local notation "u₀" => fun I => StandardParabolicFamily.p fam₀ (j₀ I)
local notation "a₀" => fun I => AdelicGroupPoints.map F (P I) G (u₀ I)

omit [Mono i.hom.hom.left] in
set_option maxHeartbeats 800000 in
theorem radicalFactor_eq (I : Index b.perm) (p : AdelicGroupPoints F (P I))
    (hN : IsClosed (N I : Set A)) :
    ∃ ha : a₀ I p ∈ Subgroup.normalizer (N I : Set A),
      radicalFactor (N I) hN ⟨a₀ I p,ha⟩ = (fam₀).halfModulus (j₀ I) p ^ 2 := by
  obtain ⟨⟨ζ,hζ⟩,hstd⟩ := standardCocharacter F G hG T i hi ν hν (R I) (roots_subset b.perm I)
  let χ := CommGroupScheme.groupHom ζ ≫ i
  have hP : (Dynamic.parabolic χ).IsRepresentedBy (u₀ I) := by
    rw [← (hstd ζ hζ).1]
    exact Standard.isRepresentedBy_parabolicHom i ν (R I)
  have hU : (Dynamic.unipotent χ).IsRepresentedBy (Standard.unipotentHom i ν (R I)) := by
    rw [← (hstd ζ hζ).2.2]
    exact Standard.isRepresentedBy_unipotentHom i ν (R I)
  refine ⟨map_parabolic_mem_normalizer F hP hU p, ?_⟩
  change (((parabolicModulus F hP hU p : ℝ≥0) : ℝ) : ℂ) = _
  rw [IwasawaCompatibleMeasure.parabolicModulus_eq_characterNorm adelicParabolicModulus hG hP hU,
    (fam₀).halfModulus_eq_sqrt (j₀ I) p, ← Complex.ofReal_pow,
    Real.sq_sqrt (NNReal.coe_nonneg _)]

set_option maxHeartbeats 1200000 in
/-- Simultaneous translation by a parabolic point fixed by the twist, centralizing
the rational Levi and in the kernel of the character. -/
theorem kernel_split_mul (hb : b.Transports)
    {ω : A →* Circle} {f : A → ℂ} {s : Set A}
    (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hf : Continuous f) (hc : HasCompactSupport f)
    (I : Index b.perm) (hr : ∀ q ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      q * τ r.val.val ∈ s ↔ q ∈ s)
    (p : AdelicGroupPoints F (P I)) (hθ : τ (a₀ I p) = a₀ I p) (ha : ω (a₀ I p) = 1)
    (hm : ∀ m : levi i ν (R I), Commute m.val (a₀ I p)) (x y : A) :
    kernel i ν hG (R I) θ ω f s (a₀ I p * x) (a₀ I p * y) =
      (fam₀).halfModulus (j₀ I) p ^ 2 * kernel i ν hG (R I) θ ω f s x y := by
  have hcl : IsClosed (N I : Set A) :=
    isClosed_adelicPoints_range F G (Standard.unipotentHom i ν (R I))
  obtain ⟨hn,he⟩ := radicalFactor_eq hG hi hν b I p hcl
  let V := radical i ν (R I)
  let := hcl.locallyCompactSpace
  obtain ⟨hsm,hconn,hu,_⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  let : CompactSpace (RationalQuotient F G V) :=
    compactSpace_rationalQuotient_range_unipotent F (Standard.unipotentHom i ν (R I)) hsm hconn hu
  let dn := normalizedHaarMeasure F G V
  let : dn.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure V
  let : dn.Regular := by
    unfold dn normalizedHaarMeasure
    exact Measure.Regular.smul (quotientMassNormalizer_ne_top F G V)
  have h := hasSum_classRow hG hi hν b hb hω hωΓ hωZ hf hc I hr
  rw [← (h _ _).tsum_eq, ← (h x y).tsum_eq, ← he, ← tsum_mul_left]
  exact tsum_congr fun m => classRow_normalizer (N I) hcl (τ).toMulEquiv ω (average hG f)
    s dn m ⟨a₀ I p,hn⟩ hθ ha (hm m) x y

end Adelic

end Langlands.TraceFormula.GeometricKernel
