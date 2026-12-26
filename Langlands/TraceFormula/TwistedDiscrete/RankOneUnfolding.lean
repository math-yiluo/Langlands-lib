import Langlands.TraceFormula.TwistedDiscrete.RankOneCutoff
import Langlands.TraceFormula.TwistedDiscrete.TruncationNesting
import Langlands.Global.AdelicParabolicPacketUnfolding
import Langlands.Global.ArthurTruncationRadicalInvariance

/-! # Unfolding products of rank-one truncation tails -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G

section Periodization

variable {P : GroupScheme (Spec (CommRingCat.of F))} (p : P ⟶ G)
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "dP" => LeftCosetSpace.haarQuotientMeasure Λ (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "I" => ParabolicRationalCosets F p

/-- The support meets at most one rational translate above each norm-one point. -/
def HasDisjointParabolicSupport (f : A → ℂ) : Prop :=
  ∀ (x : H) (a b : I), f ((a.out : R).val * x.val) ≠ 0 →
    f ((b.out : R).val * x.val) ≠ 0 → a = b

/-- With disjoint supports, integrability after periodization suffices for unfolding. -/
theorem unfold_disjoint_parabolic {f : A → ℂ} (hf : Measurable f)
    (hinv : ∀ l ∈ rationalImage F p, ∀ x, f (l * x) = f x)
    (hd : HasDisjointParabolicSupport p f)
    (hint : Integrable (fun q : Q => parabolicRationalPeriodization p f q.out.val) m) :
    Integrable (fun q : LeftCosetSpace Λ => f q.out.val) dP ∧
      ∫ q : Q, parabolicRationalPeriodization p f q.out.val ∂m =
        ∫ q : LeftCosetSpace Λ, f q.out.val ∂dP := by
  classical
  let hΓ := isDiscrete_rationalNormOneSubgroup F G
  let hΛ := isDiscrete_parabolicRationalNormOneSubgroup p
  let dh : Measure H := Measure.haar
  let B := LeftCosetSpace.fundamentalDomain Γ hΓ
  have hmem (x : H) : x ∈ Λ ↔ x.val ∈ rationalImage F p := by
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    · rintro ⟨q, hq⟩
      exact ⟨rationalNormOne F P q, ⟨q, rfl⟩, Subtype.ext hq⟩
  have hle : Λ ≤ Γ := fun x hx => (mem_rationalNormOneSubgroup_iff_val x).mpr
    (rationalImage_le_rationalSubgroup p ((hmem x).mp hx))
  have hcos : (rationalImage F p).subgroupOf R = parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  let ρ (a : I) : H := ⟨a.out.val, rationalSubgroup_le_normOneSubgroup F G a.out.property⟩
  have hρΓ (a : I) : ρ a ∈ Γ := (mem_rationalNormOneSubgroup_iff_val _).mpr a.out.property
  have hρ (x : H) (hx : x ∈ Γ) : ∃! a, x * (ρ a)⁻¹ ∈ Λ := by
    simp only [hmem]
    change ∃! a : I, x.val * (a.out : R).val⁻¹ ∈ rationalImage F p
    unfold ParabolicRationalCosets
    rw [← hcos]
    exact RankinSelbergGlobal.Unfolding.existsUnique_cosetRep _ R x.val
      ((mem_rationalNormOneSubgroup_iff_val x).mp hx)
  let fH : H → ℂ := f ∘ Subtype.val
  have hfH : Measurable fH := hf.comp measurable_subtype_coe
  have hfΛ (l : Λ) (x : H) : fH (l.val * x) = fH x := hinv _ ((hmem _).mp l.property) _
  let S (x : H) := ∑' a : I, fH (ρ a * x)
  have hS : Measurable S := Measurable.tsum fun _ => hfH.comp (measurable_const_mul _)
  have hSinv (l : Γ) (x : H) : S (l.val * x) = S x := by
    change (∑' a : I, f ((a.out : R).val * (l.val.val * x.val))) =
      ∑' a : I, f ((a.out : R).val * x.val)
    unfold ParabolicRationalCosets
    rw [← hcos]
    exact EisensteinConstantTerm.tsum_out_mul_left hinv
      ((mem_rationalNormOneSubgroup_iff_val l.val).mp l.property) x.val
  have hInt := (RankinSelbergGlobal.Unfolding.integrable_out_iff Γ hS hSinv dh B).mp hint
  have hfin : ∫⁻ x in B, ∑' a : I, ‖fH (ρ a * x)‖ₑ ∂dh ≠ ∞ := by
    refine ne_of_eq_of_ne (b := ∫⁻ x in B, ‖S x‖ₑ ∂dh) ?_ hInt.hasFiniteIntegral.ne
    apply lintegral_congr
    intro x
    dsimp only [S]
    by_cases he : ∃ a : I, fH (ρ a * x) ≠ 0
    · obtain ⟨a, ha⟩ := he
      have hz (b : I) (hb : b ≠ a) : fH (ρ b * x) = 0 :=
        Classical.byContradiction fun h => hb (hd x b a h ha)
      rw [tsum_eq_single a (fun b hb => by rw [hz b hb, enorm_zero]), tsum_eq_single a hz]
    · push Not at he
      simp [he]
  obtain ⟨ho, _, heq⟩ := EisensteinConstantTerm.integral_unfold dh
    (LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ)
    (LeftCosetSpace.fundamentalDomain_unique Γ hΓ) ρ hρΓ hρ hfH hfΛ hfin
  let E := ⋃ a : I, ρ a • B
  have hE := EisensteinConstantTerm.isFundamentalDomain_iUnion_smul hle
    (LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ)
    (LeftCosetSpace.fundamentalDomain_unique Γ hΓ) ρ hρΓ hρ dh
  have hi := (RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hfH hfΛ dh E).mp ho
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  have hB := LeftCosetSpace.isFundamentalDomain Λ hΛ dh
  refine ⟨(RankinSelbergGlobal.Unfolding.integrable_out_iff Λ hfH hfΛ dh _).mpr
    ((hB.integrableOn_iff hE hfΛ).mpr hi), ?_⟩
  rw [RankinSelbergGlobal.Unfolding.integral_out_eq Λ hfH hfΛ dh E, hE.setIntegral_eq hB hfΛ] at heq
  exact (RankinSelbergGlobal.Unfolding.integral_out_eq Γ hS hSinv dh B).trans
    (heq.symm.trans (RankinSelbergGlobal.Unfolding.integral_out_eq Λ hfH hfΛ dh _).symm)

end Periodization

variable [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (Standard.unipotentHom i ν ∅))
local notation "Δ" => simpleRelativeRoots i ν
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ ∅
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant R
local notation "Λ" => truncation hG hi D hK hρ
local notation "Γ₀" => parabolicRationalNormOneSubgroup p₀
local notation "d₀" => LeftCosetSpace.haarQuotientMeasure Γ₀ (isDiscrete_parabolicRationalNormOneSubgroup p₀)

/-- Product of the cutoff minimal constant terms, conjugate linear in the first input. -/
def minimalTailProduct (Tp : V T) (f g : A → ℂ) (x : A) : ℂ :=
  star (κ Tp f x) * κ Tp g x

local notation "W" => minimalTailProduct hG hi D hK hρ

include hν in
omit [IsAffine G.X.left] in
/-- The product descends to the minimal parabolic quotient and is constant along the radical. -/
theorem minimalTailProduct_properties (Tp : V T) {f g : A → ℂ} (hf : LI f) (hg : LI g) :
    Measurable (W Tp f g) ∧ (∀ r ∈ rationalImage F p₀, ∀ x, W Tp f g (r * x) = W Tp f g x) ∧
      ∀ n : N, ∀ x, W Tp f g (n.val * x) = W Tp f g x := by
  have hP {φ : A → ℂ} (hφ : LI φ) (r : A) (hr : r ∈ rationalImage F p₀) (x : A) :
      κ Tp φ (r * x) = κ Tp φ x := by
    have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
    change constantTerm F i ν ∅ φ (r * x) * χ Tp (r * x) = constantTerm F i ν ∅ φ x * χ Tp x
    rw [Idempotence.constantTerm_parabolicRational_mul hG hi hν (Set.empty_subset Δ) φ hφ.2.2
      ((Idempotence.mem_parabolicRationalImage_iff ∅ r).mpr hr), hcut.2.2.1 r hr]
  have hU {φ : A → ℂ} (hφ : LI φ) (n : N) (x : A) : κ Tp φ (n.val * x) = κ Tp φ x :=
    Idempotence.cutoffKernel_radical_mul hG hi hν hK hρ D (Set.empty_subset Δ) Tp φ hφ.2.2 n x
  refine ⟨(Complex.continuous_conj.measurable.comp
    (Idempotence.cutoffKernel_measurable hG hi hν D hK hρ ∅ Tp f hf)).mul
    (Idempotence.cutoffKernel_measurable hG hi hν D hK hρ ∅ Tp g hg), ?_, ?_⟩
  · intro r hr x
    unfold minimalTailProduct
    rw [hP hf r hr, hP hg r hr]
  · intro n x
    unfold minimalTailProduct
    rw [hU hf n, hU hg n]

variable {hG hi D hK hρ} {Tp : V T} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [CompleteSpace S]

include hν in
/-- An equal-parameter pairing of two canonical tails unfolds to the minimal parabolic quotient. -/
theorem IsCanonicalTruncation.unfold_tail_pairing (hS : IsCanonicalTruncation hG hi D hK hρ Tp S)
    {α : characterLattice T} (hr : Δ = {α}) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    {u v : E} {f g : A → ℂ} (hf : LI f) (hg : LI g)
    (hu : (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction f)
    (hv : (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction g) :
    Integrable (fun q : LeftCosetSpace Γ₀ => W Tp f g q.out.val) d₀ ∧
      ⟪u - S.starProjection u, v - S.starProjection v⟫_ℂ =
        ∫ q : LeftCosetSpace Γ₀, W Tp f g q.out.val ∂d₀ := by
  let product := W Tp f g
  have hprod := minimalTailProduct_properties hG hi hν D hK hρ Tp hf hg
  have hdis : HasDisjointParabolicSupport p₀ product := by
    have hne (x : A) (hx : product x ≠ 0) : χ Tp x ≠ 0 :=
      fun hz => hx (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hz))
    exact fun x a b ha hb => hd x.val a b (hne _ ha) (hne _ hb)
  have htail {w : E} {φ : A → ℂ} (hφ : LI φ)
      (hw : (U w : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ) :
      (U (w - S.starProjection w) : Q → ℂ) =ᵐ[m]
        fun q => φ q.out.val - Λ Tp φ q.out.val := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hw.sub (hS.apply_restriction hν hφ hw))
  let a := U (u - S.starProjection u)
  let b := U (v - S.starProjection v)
  have heq : (fun q : Q => ⟪a q, b q⟫_ℂ) =ᵐ[m]
      fun q => parabolicRationalPeriodization p₀ product q.out.val := by
    filter_upwards [htail hf hu, htail hg hv] with q hq hq'
    dsimp only [a, b]
    rw [RCLike.inner_apply', hq, hq']
    exact HasDisjointMinimalCutoff.tail_product hG hi hν D hK hρ hr hd f g hf.2.2 hg.2.2 q.out.val
  obtain ⟨hint, hEq⟩ := unfold_disjoint_parabolic p₀ hprod.1 hprod.2.1 hdis
    ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) a b).congr heq)
  refine ⟨hint, ?_⟩
  rw [← (U).inner_map_map, MeasureTheory.L2.inner_def]
  exact (integral_congr_ae heq).trans hEq

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
