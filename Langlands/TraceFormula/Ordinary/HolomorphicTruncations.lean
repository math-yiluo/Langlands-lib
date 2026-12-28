import Langlands.TraceFormula.Ordinary.ConstantTermDefect
import Langlands.Analysis.SeveralComplex.HolomorphicRows
import Langlands.Global.AdelicSplitComponentCorootCoordinates

/-! Mixed truncated pairings of forms with varying exponents. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis.SeveralComplex

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d r n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {rho : MatrixRepresentation G (Fin r)}

local notation "H" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback hG
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "expon" => truncatedInnerProductExponent F i ν hG hi hν D

/-- Common bounds on the number and degrees of constant-term orbits. The labels may
vary with the form. At each proper parabolic the mixed labels of the same form must
avoid the constant base when sampled along `v`. -/
def VaryingConstantTerms (K : Subgroup H) (hs : SmoothOfRelativeDimension d G.X.hom)
    (rho : MatrixRepresentation G (Fin r)) (v : V T) {I : Type} (e : I → E) : Prop :=
  ∃ b p : ℕ, ∀ j : I, ∃ (φ : H → ℂ) (lam : ∀ J : Idx, Fin b → ComplexCharacterParameter F ((𝓕).P J))
      (f : ∀ _ : Idx, Fin b → H → ℂ),
    (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top φ ∧
    (P₁ (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ ∧
    (∀ J k, (𝓕).HasPolynomialOrbit J (lam J k) p (f J k)) ∧
    (∀ J, (𝓕).constantTerm J φ = ∑ k, f J k) ∧
    ∀ J : Idx, J ≠ (𝓕).top → ∀ k k', Complex.exp (expon J (lam J k) (lam J k') v) ≠ 1

/-- Holomorphic evaluation representations for the Gram matrices of all sufficiently
deep truncations along a ray. The representation may change with the truncation. -/
def HasHolomorphicTruncations (v : V T) (e : ℕ → E) : Prop :=
  ∃ (s : ℕ) (U : Set (Fin s → ℂ)) (_ : IsOpen U) (p : U) (z : ℕ → U),
    Tendsto z atTop (nhds p) ∧ ∀ᶠ t : ℕ in atTop, ∀ (S : Submodule ℂ E) [CompleteSpace S],
      IsCanonicalTruncation hG hi D hK hρ ((t : ℝ) • v) S →
      HasHolomorphicRows z (fun n j => ⟪S.starProjection (e j), S.starProjection (e n)⟫_ℂ)

include hν in
theorem projected_inner_eq_truncated_pairing {x y : E} {φ ψ : H → ℂ}
    (hφ : (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top φ)
    (hψ : (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top ψ)
    (hx : (P₁ x : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ)
    (hy : (P₁ y : Q → ℂ) =ᵐ[m] normOneRationalRestriction ψ)
    {S : Submodule ℂ E} [CompleteSpace S] {Tp : V T}
    (htr : IsCanonicalTruncation hG hi D hK hρ Tp S) :
    ⟪S.starProjection y, S.starProjection x⟫_ℂ =
      ∫ q, normOneTruncation hG hi D hK hρ Tp (fun a => φ a) q.out *
        (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun a => ψ a) q.out) ∂m := by
  have hb {f : H → ℂ}
      (hf : (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top f) :
      IsLocallyBoundedInvariant (rationalSubgroup F G) f := by
    have hc : Continuous f := hf.2.1.1
    have hinv := hf.1
    rw [(𝓕).parabolicQuotientSubgroup_top] at hinv
    exact ⟨hc.measurable, fun C hC => hC.exists_bound_of_continuousOn hc.continuousOn, hinv⟩
  rw [← (P₁).inner_map_map, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [htr.apply_restriction hν (hb hφ) hx, htr.apply_restriction hν (hb hψ) hy]
    with q hqx hqy
  rw [hqx, hqy, normOneTruncation_restrict hG hi D hK hρ hν,
    normOneTruncation_restrict hG hi D hK hρ hν]
  rfl

private theorem exponent_apply (J : Idx) (x y : ComplexCharacterParameter F ((𝓕).P J))
    (v : V T) : expon J x y v =
    letI := (𝓕).affineP J
    letI := (𝓕).finiteTypeP J
    complexParameterPairing F ((𝓕).P J)
      (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F ((𝓕).P J))
      (toCharacterDual F i ν J.val (v - ArthurRelative.levelProjection hG hi ν D Δ v)) := rfl

private theorem exponent_split (J : Idx) (x y : ComplexCharacterParameter F ((𝓕).P J))
    (v : V T) : expon J x y v = expon J x 0 v + (expon J 0 y v - expon J 0 0 v) := by
  let := (𝓕).affineP J
  let := (𝓕).finiteTypeP J
  let t := toCharacterDual F i ν J.val (v - ArthurRelative.levelProjection hG hi ν D Δ v)
  let L : ComplexCharacterParameter F ((𝓕).P J) →ₗ[ℂ] ℂ := {
    toFun := fun z => complexParameterPairing F ((𝓕).P J) z t
    map_add' := fun z z' => by rw [map_add]; rfl
    map_smul' := fun c z => by rw [map_smul]; rfl }
  let r₀ := (2 : ℂ) • halfModulusParameter F ((𝓕).P J)
  let Y := parameterConj F ((𝓕).P J)
  change L (x + Y y - r₀) = L (x + Y 0 - r₀) + (L (0 + Y y - r₀) - L (0 + Y 0 - r₀))
  simp only [map_sub, map_add, map_zero]
  abel

private theorem exponent_top (x y : ComplexCharacterParameter F ((𝓕).P (𝓕).top))
    (v : V T) : expon (𝓕).top x y v = 0 := by
  have hz : toCharacterDual F i ν (𝓕).top.val (v - ArthurRelative.levelProjection hG hi ν D Δ v) = 0 := by
    rw [show (𝓕).top.val = Δ from rfl, map_sub,
      toCharacterDual_levelProjection hG hi hν D (J := Δ) subset_rfl v, sub_self]
  refine (exponent_apply hG hi hν D (𝓕).top x y v).trans ?_
  simp only [hz]
  let := (𝓕).affineP (𝓕).top
  let := (𝓕).finiteTypeP (𝓕).top
  exact map_zero (complexParameterPairing F ((𝓕).P (𝓕).top)
    (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F ((𝓕).P (𝓕).top)))

/-- No orthonormal sequence has both bounded varying orbit data and holomorphic
truncation matrices along the same strictly positive direction. -/
theorem not_orthonormal_of_holomorphicTruncations
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKs : ∀ J : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hr : IsClosedSubgroup rho) (v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v)
    {e : ℕ → E} (hdata : VaryingConstantTerms hG hi hν D K hs rho v e)
    (han : HasHolomorphicTruncations hG hi D hK hρ v e) : ¬ Orthonormal ℂ e := by
  intro he
  obtain ⟨b, p, hdata⟩ := hdata
  choose φ lam f haut heq hpoly hct hdiag using hdata
  obtain ⟨s, U, hU, z₀, z, hz, hrows⟩ := han
  obtain ⟨c, hc⟩ := truncatedInnerProductPolyExp F G T i ν hG hi hν D hρ K hmax hK hKs hpos
    rho hs hr (Measure.haar : Measure (normOneSubgroup F G)) inferInstance
  obtain ⟨l, hl⟩ := hc b p
  obtain ⟨N, S, hS, htr⟩ := exists_truncationExhaustion hG hi hν D hK hρ v hv
  have hdeep (β : characterLattice T) (hβ : β ∈ simpleFinset ν hG hi) :
      ∀ᶠ j : ℕ in atTop, c < eval T β ((j : ℝ) • v) := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (hv β ((mem_simpleFinset hG hi).mp hβ))
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht.eventually (eventually_gt_atTop c)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hrows.and
    ((eventually_all_finset (simpleFinset ν hG hi)).mpr hdeep))
  have : Finite Idx := (Set.Finite.finite_subsets (𝓕).finite_simpleRoots).to_subtype
  let Jp := {J : Idx // J ≠ (𝓕).top}
  let _ := Fintype.ofFinite Jp
  let a := fun (q : Jp × Fin b × Fin b) (n : ℕ) =>
    Complex.exp (expon q.1.val (lam n q.1.val q.2.1) 0 v)
  let a' := fun (q : Jp × Fin b × Fin b) (j : ℕ) =>
    Complex.exp (expon q.1.val 0 (lam j q.1.val q.2.2) v - expon q.1.val 0 0 v)
  have hab (q : Jp × Fin b × Fin b) (n j : ℕ) : a q n * a' q j =
      Complex.exp (expon q.1.val (lam n q.1.val q.2.1) (lam j q.1.val q.2.2) v) := by
    rw [exponent_split hG hi hν D, Complex.exp_add]
  let B := fun n j k : ℕ => ⟪(S (k + M)).starProjection (e j), (S (k + M)).starProjection (e n)⟫_ℂ
  refine no_diagonal_polyExp_limit a a' hU hz (((M + N : ℕ) : ℝ) • v) v l ?_ B ?_ ?_
    (fun n j => ⟪e j, e n⟫_ℂ) ?_ (fun _ _ h => he.2 (ne_of_lt h)) ?_
  · intro q n
    rw [hab]
    exact hdiag n _ q.1.property _ _
  · intro k
    exact (hM (k + M + N) (by omega)).1 _ (htr.2.2 (k + M)).1
  · intro n j
    obtain ⟨P, hP, hpair⟩ := hl (φ n) (φ j) (haut n) (haut j) (fun _ => b) (fun _ => b)
      (fun _ => le_rfl) (fun _ => le_rfl) (lam n) (lam j) (f n) (f j) (hpoly n) (hpoly j)
      (hct n) (hct j)
    refine ⟨_, P, hP, ?_, fun k => ?_⟩
    · rintro _ ⟨J, t, t', rfl⟩
      by_cases hJ : J = (𝓕).top
      · subst J
        left
        rw [exponent_top hG hi hν D, Complex.exp_zero]
      · exact Or.inr ⟨(⟨J, hJ⟩, t, t'), (hab (⟨J, hJ⟩, t, t') n j).symm⟩
    · have hid := (projected_inner_eq_truncated_pairing hG hi hν D hK hρ (haut n) (haut j)
        (heq n) (heq j) (htr.2.2 (k + M)).1).trans
        (hpair _ fun β hβ => (hM _ (by omega)).2 β ((mem_simpleFinset hG hi).mpr hβ))
      rw [← add_smul, show ((M + N : ℕ) : ℝ) + k = ((k + M + N : ℕ) : ℝ) by push_cast; ring]
      exact hid
  · intro n j
    exact ((htr.tendsto hν (e j)).inner (htr.tendsto hν (e n))).comp (tendsto_add_atTop_nat M)
  · intro n
    simp [inner_self_eq_norm_sq_to_K, he.1 n]

end Langlands.TraceFormula.Ordinary
