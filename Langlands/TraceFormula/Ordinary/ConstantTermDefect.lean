import Langlands.TraceFormula.Ordinary.TruncationDefect
import Langlands.Global.AdelicTruncatedInnerProductPolyExpProof
import Langlands.Analysis.PolynomialExponentialSpace

/-! # Finiteness from common exponents of the standard constant terms -/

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

/-- Restrict a family with finitely many common exponents to samples on a ray.
The real differences from one lie in a finite-dimensional space. -/
theorem finite_span_of_sampled_polyExp {B : Type*} [AddCommGroup B] [Module ℝ B]
    {I J : Type*} [Fintype J] (lam : J → B →ₗ[ℝ] ℂ) (l : ℕ) (v : B) (a : ℕ → ℝ)
    (u : I → ℕ → ℝ)
    (h : ∀ i, ∃ P : B → ℂ, IsPolyExpWithin (Set.range lam) l P ∧
      ∀ n, u i n = 1 - (P (a n • v)).re) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range u)) := by
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  let w := fun j => (lam j).comp L
  let W := polyExpSpace w l
  have : FiniteDimensional ℂ W := finiteDimensional_polyExpSpace w l
  have : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let R : ℝ × W →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x n => x.1 - (x.2.val (a n)).re
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  refine Submodule.finiteDimensional_of_le (show Submodule.span ℝ (Set.range u) ≤ R.range from ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨P, hp, he⟩ := h i
  have hP : P ∘ L ∈ W := by
    refine mem_polyExpSpace_of_isPolyExpWithin ?_ (hp.comp_linear L) (Nat.le_succ _)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  exact ⟨(1, ⟨P ∘ L, hP⟩), funext fun n => (he n).symm⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d r n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {rho : MatrixRepresentation G (Fin r)}

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback hG
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- For each standard parabolic use a single finite list of labels and a
common degree bound. The coefficients may depend on the vector. -/
def CommonConstantTerms (K : Subgroup H) (hs : SmoothOfRelativeDimension d G.X.hom)
    (rho : MatrixRepresentation G (Fin r)) {I : Type} (e : I → E) : Prop :=
  ∃ (b p : ℕ) (lam : ∀ J : Idx, Fin b → ComplexCharacterParameter F ((𝓕).P J)),
    ∀ j : I, ∃ (φ : H → ℂ) (f : ∀ _ : Idx, Fin b → H → ℂ),
      (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top φ ∧
      (P₁ (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ ∧
      (∀ J k, (𝓕).HasPolynomialOrbit J (lam J k) p (f J k)) ∧
      ∀ J, (𝓕).constantTerm J φ = ∑ k, f J k

include hν in
theorem projected_norm_sq_eq_truncated_pairing {x : E} {φ : H → ℂ}
    (haut : (𝓕).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕).top φ)
    (he : (P₁ x : Q → ℂ) =ᵐ[m] normOneRationalRestriction φ)
    {S : Submodule ℂ E} [CompleteSpace S] {Tp : V T}
    (htr : IsCanonicalTruncation hG hi D hK hρ Tp S) :
    (‖S.starProjection x‖ : ℂ) ^ 2 =
      ∫ q, normOneTruncation hG hi D hK hρ Tp (fun a => φ a) q.out *
        (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun a => φ a) q.out) ∂m := by
  have hc : Continuous φ := haut.2.1.1
  have hinv := haut.1
  rw [(𝓕).parabolicQuotientSubgroup_top] at hinv
  have hl : IsLocallyBoundedInvariant (rationalSubgroup F G) φ :=
    ⟨hc.measurable, fun C hC => hC.exists_bound_of_continuousOn hc.continuousOn, hinv⟩
  have ha := htr.apply_restriction hν hl he
  rw [← (P₁).norm_map (S.starProjection x)]
  trans ⟪P₁ (S.starProjection x), P₁ (S.starProjection x)⟫_ℂ
  · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with q hq
  rw [hq, normOneTruncation_restrict hG hi D hK hρ hν]
  rfl

include D hK hρ in
/-- Within a bounded eigenvalue window, common constant-term data force
finiteness. We sample along the generic cocharacter. -/
theorem finite_eigenfamily_of_commonConstantTerms
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKs : ∀ J : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hr : IsClosedSubgroup rho) {Y : Fin n → smoothModel F d}
    {U : OpenSubgroup Hf} (hU : IsCompact (U : Set Hf)) (hk : HasFrameKernels hs Y U)
    {I : Type} {e : I → E} (he : Orthonormal ℂ e) {L : ℝ}
    (heig : ∀ j, ∃ s : ℂ, ‖s‖ ≤ L ∧ e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ Y) π₀ U s)
    (hdata : CommonConstantTerms hG hi hν K hs rho e) : Finite I := by
  obtain ⟨b, p, lam, hdata⟩ := hdata
  obtain ⟨c, hc⟩ := truncatedInnerProductPolyExp F G T i ν hG hi hν D hρ K hmax hK hKs hpos
    rho hs hr (Measure.haar : Measure (normOneSubgroup F G)) inferInstance
  obtain ⟨l, hl⟩ := hc b p
  let v : V T := (1 : ℝ) ⊗ₜ[ℤ] ν
  have hv : ∀ β ∈ Δ, 0 < eval T β v := fun _ hβ => cocharacter_simple_pos hβ
  obtain ⟨N, S, hS, htr⟩ := exists_truncationExhaustion hG hi hν D hK hρ v hv
  have hdeep (β : characterLattice T) (hβ : β ∈ simpleFinset ν hG hi) :
      ∀ᶠ j : ℕ in atTop, c < eval T β ((j : ℝ) • v) := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (hv β ((mem_simpleFinset hG hi).mp hβ))
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht.eventually (eventually_gt_atTop c)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_all_finset (simpleFinset ν hG hi)).mpr hdeep)
  refine finite_eigenfamily_of_truncationDefect hG hU hk he heig (S := fun j => S (j + M))
    (fun j => (htr.2.2 (j + M)).2) (fun x => (htr.tendsto hν x).comp (tendsto_add_atTop_nat M)) ?_
  have : Finite Idx := (Set.Finite.finite_subsets (𝓕).finite_simpleRoots).to_subtype
  let _ := Fintype.ofFinite Idx
  let w := fun a : Idx × Fin b × Fin b =>
    truncatedInnerProductExponent F i ν hG hi hν D a.1 (lam a.1 a.2.1) (lam a.1 a.2.2)
  refine finite_span_of_sampled_polyExp w l v (fun j => ((j + M + N : ℕ) : ℝ)) _ ?_
  intro j
  obtain ⟨φ, f, haut, heq, hpoly, hct⟩ := hdata j
  obtain ⟨P, hP, hpair⟩ := hl φ φ haut haut (fun _ => b) (fun _ => b)
    (fun _ => le_rfl) (fun _ => le_rfl) lam lam f f hpoly hpoly hct hct
  refine ⟨P, hP.mono_exponents ?_, fun t => ?_⟩
  · rintro _ ⟨J, k, k', rfl⟩
    exact ⟨(J, k, k'), rfl⟩
  · have hident := (projected_norm_sq_eq_truncated_pairing hG hi hν D hK hρ haut heq
        (htr.2.2 (t + M)).1).trans
      (hpair _ (fun β hβ => hM _ (by omega) β ((mem_simpleFinset hG hi).mpr hβ)))
    rw [truncationDefect, ← hident, ← Complex.ofReal_pow, Complex.ofReal_re]

end Langlands.TraceFormula.Ordinary
