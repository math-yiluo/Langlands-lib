import Langlands.TraceFormula.L2Factorization.TraceTransfer
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Langlands.TraceFormula.AdelicFactorizationLocalControl

/-! # Spherical Hecke scalars on an isotypic component of `L²([G])` -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

universe uA uG uE uI

section Generic

variable {H : Type uE} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The chosen-basis trace is homogeneous; no trace-class hypothesis is needed. -/
theorem operatorTrace_smul_any (c : ℂ) (A : H →L[ℂ] H) :
    operatorTrace (c • A) = c * operatorTrace A := by
  unfold operatorTrace traceIn
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
  exact tsum_mul_left

omit [CompleteSpace H] in
/-- A list product of operators, each of which on `C` is a scalar multiple of a second operator
that maps `C` into itself, is on `C` the product of the scalars times the product of the
second operators. -/
theorem list_prod_apply_eq_smul {Idx : Type uI} (C : Submodule ℂ H) (Y Y' : Idx → H →L[ℂ] H)
    (c : Idx → ℂ) (hmaps : ∀ q, ∀ x ∈ C, Y' q x ∈ C) (hY : ∀ q, ∀ x ∈ C, Y q x = c q • Y' q x) :
    ∀ (l : List Idx), ∀ x ∈ C,
      (l.map Y).prod x = (l.map c).prod • (l.map Y').prod x ∧ (l.map Y').prod x ∈ C := by
  intro l
  induction l with
  | nil => intro x hx; simp [hx]
  | cons a l ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    simp only [List.map_cons, List.prod_cons]
    change (Y a) ((l.map Y).prod x) = (c a * (l.map c).prod) • (Y' a) ((l.map Y').prod x) ∧
      (Y' a) ((l.map Y').prod x) ∈ C
    refine ⟨?_, hmaps a _ h2⟩
    rw [h1, map_smul, hY a _ h2, smul_smul, mul_comm]

omit [CompleteSpace H] in
/-- If an operator commutes with the orthogonal projection onto `C` and agrees on `C` with a
scalar multiple of another such operator, the two compressions to `C` of their composites with
any `Z` differ by that scalar. -/
theorem summandCompression_comp_eq_smul (C : Submodule ℂ H) [CompleteSpace C]
    (L L' Z : H →L[ℂ] H) (c : ℂ) (hL : Commute C.starProjection L)
    (hL' : Commute C.starProjection L') (hLL' : ∀ x ∈ C, L x = c • L' x) :
    summandCompression C (L ∘L Z) = c • summandCompression C (L' ∘L Z) := by
  ext y
  change C.starProjection (L (Z y)) = c • C.starProjection (L' (Z y))
  have h1 := congrArg (fun T : H →L[ℂ] H => T (Z y)) hL.eq
  have h2 := congrArg (fun T : H →L[ℂ] H => T (Z y)) hL'.eq
  change C.starProjection (L (Z y)) = L (C.starProjection (Z y)) at h1
  change C.starProjection (L' (Z y)) = L' (C.starProjection (Z y)) at h2
  rw [h1, h2, hLL' _ (C.starProjection_apply_mem _)]

end Generic

section Local

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] (ν : Measure Gv)
  [ν.IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (inc : Gv →* A)
  (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun y => π (inc y) x)

local notation "Y" => RestrictedTensor.heckeOperator ν π inc hπnorm hcont

/-- For a right invariant Haar measure, the Hecke operator of a test function that is right
invariant under `k` absorbs `π (inc k)` on the right. -/
theorem heckeOperator_apply_rightTranslate [ν.IsMulRightInvariant] (f : SchwartzBruhat Gv)
    (k : Gv) (hk : ∀ g, f (g * k) = f g) (x : E) :
    Y f (π (inc k) x) = Y f x := by
  rw [RestrictedTensor.heckeOperator_apply, RestrictedTensor.heckeOperator_apply]
  calc ∫ y, f y • π (inc y) (π (inc k) x) ∂ν = ∫ y, f (y * k) • π (inc (y * k)) x ∂ν := by
        congr 1
        funext y
        rw [hk y, map_mul, map_mul]
        rfl
    _ = ∫ y, f y • π (inc y) x ∂ν := integral_mul_right_eq_self (fun y => f y • π (inc y) x) k

/-- **Absorption of the fixed-vector projection.** For a right invariant Haar measure and a test
function `f` right invariant under the compact open subgroup `K`, the Hecke operator of `f`
absorbs the Hecke operator of the normalized indicator of `K`. -/
theorem heckeOperator_apply_normalizedIndicator [ν.IsMulRightInvariant]
    (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv)) (f : SchwartzBruhat Gv)
    (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) (x : E) :
    Y f (Y (Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.normalizedIndicator ν K hK))
      x) = Y f x := by
  set e := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.normalizedIndicator ν K hK)
  have hint : Integrable (fun k => e k • π (inc k) x) ν :=
    Analysis.isometricActionIntegrand_integrable ν (π.comp inc) (fun y x => hπnorm (inc y) x)
      (fun x => (hcont x).aestronglyMeasurable) e (e.integrable ν) x
  rw [RestrictedTensor.heckeOperator_apply ν π inc hπnorm hcont e,
    ← (Y f).integral_comp_comm hint]
  have hpt : ∀ k, Y f (e k • π (inc k) x) = e k • Y f x := by
    intro k
    rw [map_smul]
    by_cases hk : k ∈ K
    · rw [heckeOperator_apply_rightTranslate ν π inc hπnorm hcont f k (hf k hk)]
    · have : e k = 0 := by
        change Hecke.HeckeAlgebra.normalizedIndicator ν K hK k = 0
        rw [Hecke.HeckeAlgebra.normalizedIndicator_apply,
          Set.indicator_of_notMem (show k ∉ (K : Set Gv) from hk), mul_zero]
      rw [this, zero_smul, zero_smul]
  simp_rw [hpt]
  rw [integral_smul_const]
  have h1 : (∫ k, e k ∂ν) = 1 := by
    change (∫ k, (ν.real (K : Set Gv) : ℂ)⁻¹ *
      (K : Set Gv).indicator (fun _ => (1 : ℂ)) k ∂ν) = 1
    rw [integral_const_mul, integral_indicator_const 1 K.isOpen.measurableSet]
    simpa only [Complex.real_smul, smul_eq_mul, mul_one] using
      inv_mul_cancel₀ (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero ν K hK)
  rw [h1, one_smul]

/-- The Hecke operator of the normalized indicator of `K` takes values in the `K`-fixed
vectors. -/
theorem heckeOperator_normalizedIndicator_fixed (K : OpenSubgroup Gv)
    (hK : IsCompact (K : Set Gv)) (k : Gv) (hk : k ∈ K) (x : E) :
    π (inc k) (Y (Hecke.HeckeAlgebra.toTestFunction ν
      (Hecke.HeckeAlgebra.normalizedIndicator ν K hK)) x) =
      Y (Hecke.HeckeAlgebra.toTestFunction ν
        (Hecke.HeckeAlgebra.normalizedIndicator ν K hK)) x :=
  integratedIsometricAction_leftFixed ν (π.comp inc) _ _ _ _ k
    (fun g => (Hecke.HeckeAlgebra.normalizedIndicator_mem_biInvariant ν K hK).1 ⟨k, hk⟩ g) x

omit [ν.IsHaarMeasure] [CompleteSpace E] in
/-- The inverse of an intertwining linear isometric equivalence of invariant subspaces is
intertwining. -/
theorem intertwine_symm {P Q : Submodule ℂ E} (hP : ∀ a, ∀ x ∈ P, π a x ∈ P)
    (hQ : ∀ a, ∀ x ∈ Q, π a x ∈ Q) (V : P ≃ₗᵢ[ℂ] Q)
    (hV : ∀ a (x : P), (V ⟨π a x, hP a x x.2⟩ : E) = π a (V x)) (a : A) (y : Q) :
    (V.symm ⟨π a y, hQ a y y.2⟩ : E) = π a (V.symm y) := by
  have h : V ⟨π a (V.symm y), hP a _ (V.symm y).2⟩ = ⟨π a y, hQ a y y.2⟩ := by
    apply Subtype.ext
    rw [hV, LinearIsometryEquiv.apply_symm_apply]
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

omit [IsTopologicalGroup Gv] in
/-- **Transport of Hecke operators.** An intertwining linear isometric equivalence `V` of
closed invariant subspaces commutes with the Hecke operator of every test function. -/
theorem heckeOperator_intertwine
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    {P Q : Submodule ℂ E} (hPc : IsClosed (P : Set E)) (hP : ∀ a, ∀ x ∈ P, π a x ∈ P)
    (V : P ≃ₗᵢ[ℂ] Q) (hV : ∀ a (x : P), (V ⟨π a x, hP a x x.2⟩ : E) = π a (V x))
    (f : SchwartzBruhat Gv) (x : P) :
    ∃ hx : Y f x ∈ P, Y f (V x : E) = (V ⟨Y f x, hx⟩ : E) := by
  have : CompleteSpace P := hPc.completeSpace_coe
  have hx : Y f x ∈ P :=
    L2Factorization.integratedIsometricAction_mapsTo ν (π.comp inc)
      (fun y => hπinner (inc y)) (fun y x => hπnorm (inc y) x)
      (fun x => (hcont x).aestronglyMeasurable) f (f.integrable ν) P
      (fun y => hP (inc y)) x x.2
  refine ⟨hx, ?_⟩
  set W : E →L[ℂ] E := Q.subtypeL ∘L
    ((V : P ≃ₗᵢ[ℂ] Q).toContinuousLinearEquiv : P →L[ℂ] Q) ∘L P.orthogonalProjectionOnto
  have hW : ∀ z (hz : z ∈ P), W z = (V ⟨z, hz⟩ : E) := by
    intro z hz
    change ((V (P.orthogonalProjectionOnto z)) : E) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨z, hz⟩ : P)]
  have hint : Integrable (fun y => f y • π (inc y) (x : E)) ν :=
    Analysis.isometricActionIntegrand_integrable ν (π.comp inc) (fun y x => hπnorm (inc y) x)
      (fun x => (hcont x).aestronglyMeasurable) f (f.integrable ν) x
  rw [← hW _ hx, ← hW _ x.2, RestrictedTensor.heckeOperator_apply,
    RestrictedTensor.heckeOperator_apply, ← W.integral_comp_comm hint]
  congr 1
  funext y
  rw [map_smul, hW _ (hP (inc y) x x.2), hW _ x.2]
  congr 1
  exact (hV (inc y) x).symm

/-- **Spherical scalars on an isotypic sum.** Let `P₀` be a closed invariant subspace on whose
`K`-fixed vectors the Hecke operator of `f` acts by `χ`, and let `P j` be closed invariant
subspaces unitarily equivalent to `P₀`. If the Haar measure is right invariant and `f` is right
`K`-invariant, then on the sum of the `P j` the Hecke operator of `f` is `χ` times the Hecke
operator of the normalized indicator of `K`. -/
theorem heckeOperator_eq_smul_of_isotypic [ν.IsMulRightInvariant]
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv)) (f : SchwartzBruhat Gv)
    (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) (χ : ℂ) (P₀ : Submodule ℂ E)
    (hP₀c : IsClosed (P₀ : Set E)) (hP₀ : ∀ a, ∀ x ∈ P₀, π a x ∈ P₀)
    (hχ : ∀ x ∈ P₀, (∀ k ∈ K, π (inc k) x = x) → Y f x = χ • x)
    {J : Type uI} (P : J → Submodule ℂ E) (hPc : ∀ j, IsClosed (P j : Set E))
    (hPi : ∀ j, ∀ a, ∀ x ∈ P j, π a x ∈ P j)
    (hPeq : ∀ j, UnitarilyEquivalentSubspaces π (P j) P₀ (hPi j)) :
    ∀ x ∈ ⨆ j, P j, Y f x = χ • Y (Hecke.HeckeAlgebra.toTestFunction ν
      (Hecke.HeckeAlgebra.normalizedIndicator ν K hK)) x := by
  set e := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.normalizedIndicator ν K hK)
  let M : Submodule ℂ E := LinearMap.ker ((Y f ∘L Y e - χ • Y e : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hle : ∀ j, P j ≤ M := by
    intro j x hx
    have : CompleteSpace (P j) := (hPc j).completeSpace_coe
    obtain ⟨V, hV⟩ := hPeq j
    have hz : Y e x ∈ P j :=
      L2Factorization.integratedIsometricAction_mapsTo ν (π.comp inc)
        (fun y => hπinner (inc y)) (fun y x => hπnorm (inc y) x)
        (fun x => (hcont x).aestronglyMeasurable) e (e.integrable ν) (P j)
        (fun y => hPi j (inc y)) x hx
    set z : P j := ⟨Y e x, hz⟩
    have hwfix : ∀ k ∈ K, π (inc k) (V z : E) = V z := by
      intro k hk
      rw [← hV]
      congr 2
      exact Subtype.ext (heckeOperator_normalizedIndicator_fixed ν π inc hπnorm hcont K hK k hk x)
    have hw := hχ (V z) (V z).2 hwfix
    obtain ⟨hmem, htr⟩ := heckeOperator_intertwine ν π inc hπnorm hcont hπinner hP₀c hP₀
      V.symm (intertwine_symm π (hPi j) hP₀ V hV) f (V z)
    have hVz : (⟨Y f (V z), hmem⟩ : P₀) = χ • V z := Subtype.ext hw
    rw [hVz, LinearIsometryEquiv.symm_apply_apply, map_smul,
      LinearIsometryEquiv.symm_apply_apply] at htr
    change (Y f ∘L Y e - χ • Y e) x = 0
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply]
    rw [htr]
    simp [z]
  intro x hx
  have hxM : x ∈ M := iSup_le hle hx
  change (Y f ∘L Y e - χ • Y e) x = 0 at hxM
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, sub_eq_zero,
    heckeOperator_apply_normalizedIndicator ν π inc hπnorm hcont K hK f hf] at hxM
  exact hxM

end Local

section Adelic

open Langlands.TraceFormula.L2Factorization

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

local notation "L2" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)

/-- The Hecke operator `∫ f(y) R(y) dμ_q(y)` of a test function at the finite place `q`, acting on
`L²([G])` through the right regular representation. -/
abbrev placeHeckeOperator (hG : IsConnectedReductive G) (q : Langlands.Global.FinitePlace F)
    (μq : Measure (PlaceGroupPoints F G (.inr q))) [μq.IsHaarMeasure]
    (f : SchwartzBruhat (PlaceGroupPoints F G (.inr q))) : L2 →L[ℂ] L2 :=
  RestrictedTensor.heckeOperator μq (Rb F G hG) (ofPlace F G (.inr q)) (norm_Rb F G hG)
    (continuous_αq F G hG q) f

omit [LocallyOfFiniteType G.X.hom] in
/-- With `μ(U q) = 1`, the normalized indicator of `U q` is the indicator of `U q`. -/
theorem normalizedIndicator_apply_of_measure_eq_one (q : Langlands.Global.FinitePlace F)
    (ν : Measure (PlaceGroupPoints F G (.inr q))) [ν.IsHaarMeasure]
    (hUq : IsCompact (U q : Set (PlaceGroupPoints F G (.inr q)))) (hν : ν (U q) = 1)
    (y : PlaceGroupPoints F G (.inr q)) :
    Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.normalizedIndicator ν (U q) hUq) y =
      (U q : Set (PlaceGroupPoints F G (.inr q))).indicator (fun _ => (1 : ℂ)) y := by
  change Hecke.HeckeAlgebra.normalizedIndicator ν (U q) hUq y = _
  rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Measure.real, hν, ENNReal.toReal_one,
    Complex.ofReal_one, inv_one, one_mul]

omit [LocallyOfFiniteType G.X.hom] in
open Classical in
/-- Placing the indicator of `U q` at the places `q ∈ T ⊆ S` of a restricted test function
gives the restricted test function on `S \ T`. -/
theorem restrictedTest_eq_sdiff (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs fs' : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (S T : Finset (Langlands.Global.FinitePlace F)) (hT : T ⊆ S)
    (hfs : ∀ q ∉ T, fs' q = fs q)
    (hind : ∀ q ∈ T, ∀ y, fs' q y = (U q : Set (PlaceGroupPoints F G (.inr q))).indicator
      (fun _ => (1 : ℂ)) y) :
    restrictedTest F G U finf fs' S = restrictedTest F G U finf fs (S \ T) := by
  classical
  funext x
  simp only [restrictedTest, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : ∀ p ∉ S \ T, atPlace F G (.inr p) x ∈ U p
  · have h' : ∀ p ∉ S, atPlace F G (.inr p) x ∈ U p :=
      fun p hp => h p fun hm => hp (Finset.mem_sdiff.mp hm).1
    rw [ite_eq_left h', ite_eq_left h]
    congr 1
    rw [← Finset.prod_sdiff hT]
    have hTone : ∏ p ∈ T, fs' p (atPlace F G (.inr p) x) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [hind p hp, Set.indicator_of_mem]
      exact h p fun hm => (Finset.mem_sdiff.mp hm).2 hp
    rw [hTone, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfs p (Finset.mem_sdiff.mp hp).2]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p, hp, hpU⟩ := h
    split_ifs with h'
    · have hpS : p ∈ S := by
        by_contra hpS
        exact hpU (h' p hpS)
      have hpT : p ∈ T := by
        by_contra hpT
        exact hp (Finset.mem_sdiff.mpr ⟨hpS, hpT⟩)
      rw [Finset.prod_eq_zero hpS (by rw [hind p hpT, Set.indicator_of_notMem hpU]), mul_zero]
    · rfl

/-- **Spherical factors on an invariant subspace.** Let `C` be a closed invariant subspace of
`L²([G])` and `T ⊆ S` finite sets of finite places with `S ⊇ Ebad`. Suppose that two families
of local test functions `fs`, `fs'` agree outside `T`, and that for `q ∈ T` the Hecke operator
of `fs q` is on `C` the scalar `c q` times that of `fs' q`. Then, for every bounded operator
`B`, the compressions to `C` of `R(f) ∘ B` and `R(f') ∘ B`, with `f` and `f'` the restricted
test functions of `fs` and `fs'` on `S`, differ by the factor `∏_{q ∈ T} c q`. -/
theorem summandCompression_restrictedTest_eq_smul (hG : IsConnectedReductive G)
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1)
    (C : Submodule ℂ L2) [CompleteSpace C] (hC : ∀ g, ∀ x ∈ C, Rb F G hG g x ∈ C)
    (S T : Finset (Langlands.Global.FinitePlace F)) (hS : Ebad ⊆ S) (hT : T ⊆ S)
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (fs fs' : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hfs : ∀ q ∉ T, fs q = fs' q) (c : Langlands.Global.FinitePlace F → ℂ)
    (hc : ∀ q ∈ T, ∀ x ∈ C,
      placeHeckeOperator hG q (μp q) (fs q) x = c q • placeHeckeOperator hG q (μp q) (fs' q) x)
    (hf : Integrable (restrictedTest F G U finf fs S)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf' : Integrable (restrictedTest F G U finf fs' S)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (B : L2 →L[ℂ] L2) :
    summandCompression C
        (canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L B) =
      (∏ q ∈ T, c q) • summandCompression C
        (canonicalIntegratedAction F G hG (restrictedTest F G U finf fs' S) hf' ∘L B) := by
  classical
  obtain ⟨κ, -, hsplit⟩ :=
    exists_restrictedTest_split U hG hU hUint hii μp μinf Ebad hμU
  rw [hsplit S hS finf hfinf fs hf, hsplit S hS finf hfinf fs' hf']
  have hcomm : ∀ q (f : SchwartzBruhat (PlaceGroupPoints F G (.inr q))),
      Commute C.starProjection (RestrictedTensor.heckeOperator (μp q) (Rb F G hG)
        (ofPlace F G (.inr q)) (norm_Rb F G hG) (continuous_αq F G hG q) f) := fun q f =>
    Analysis.commute_integratedIsometricAction (μp q)
      ((Rb F G hG).comp (ofPlace F G (.inr q))) _ _ f (f.integrable (μp q)) C.starProjection
      fun g => ContinuousLinearMap.ext fun y =>
        IsotypicTrace.starProjection_commute (Rb F G hG) (inner_Rb F G hG) C _
          (hC _) (hC _) y
  have hmaps : ∀ q (f : SchwartzBruhat (PlaceGroupPoints F G (.inr q))), ∀ x ∈ C,
      RestrictedTensor.heckeOperator (μp q) (Rb F G hG) (ofPlace F G (.inr q)) (norm_Rb F G hG)
        (continuous_αq F G hG q) f x ∈ C := fun q f =>
    integratedIsometricAction_mapsTo (μp q) ((Rb F G hG).comp (ofPlace F G (.inr q)))
      (fun g => inner_Rb F G hG _) (fun g x => norm_Rb F G hG _ x)
      (fun x => (continuous_αq F G hG q x).aestronglyMeasurable) f (f.integrable (μp q)) C
      (fun g => hC _)
  have hlist := list_prod_apply_eq_smul C
    (fun q => RestrictedTensor.heckeOperator (μp q) (Rb F G hG) (ofPlace F G (.inr q))
      (norm_Rb F G hG) (continuous_αq F G hG q) (fs q))
    (fun q => RestrictedTensor.heckeOperator (μp q) (Rb F G hG) (ofPlace F G (.inr q))
      (norm_Rb F G hG) (continuous_αq F G hG q) (fs' q))
    (fun q => if q ∈ T then c q else 1)
    (fun q => hmaps q (fs' q)) (fun q x hx => by
      by_cases hq : q ∈ T
      · rw [ite_eq_left hq]
        exact hc q hq x hx
      · rw [ite_eq_right hq, one_smul, hfs q hq]) S.toList
  have hprod : (S.toList.map fun q => if q ∈ T then c q else 1).prod = ∏ q ∈ T, c q := by
    rw [Finset.prod_map_toList, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  refine summandCompression_comp_eq_smul C _ _ _ _
    (Commute.list_prod_right _ _ fun x hx => ?_) (Commute.list_prod_right _ _ fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact hcomm q _
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact hcomm q _
  · rw [← hprod]
    exact (hlist x hx).1

/-- The trace form of `summandCompression_restrictedTest_eq_smul`. -/
theorem operatorTrace_summandCompression_restrictedTest (hG : IsConnectedReductive G)
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (Ebad : Finset (Langlands.Global.FinitePlace F)) (hμU : ∀ p ∉ Ebad, μp p (U p) = 1)
    (C : Submodule ℂ L2) [CompleteSpace C] (hC : ∀ g, ∀ x ∈ C, Rb F G hG g x ∈ C)
    (S T : Finset (Langlands.Global.FinitePlace F)) (hS : Ebad ⊆ S) (hT : T ⊆ S)
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (fs fs' : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hfs : ∀ q ∉ T, fs q = fs' q) (c : Langlands.Global.FinitePlace F → ℂ)
    (hc : ∀ q ∈ T, ∀ x ∈ C,
      placeHeckeOperator hG q (μp q) (fs q) x = c q • placeHeckeOperator hG q (μp q) (fs' q) x)
    (hf : Integrable (restrictedTest F G U finf fs S)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf' : Integrable (restrictedTest F G U finf fs' S)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (B : L2 →L[ℂ] L2) :
    operatorTrace (summandCompression C
        (canonicalIntegratedAction F G hG (restrictedTest F G U finf fs S) hf ∘L B)) =
      (∏ q ∈ T, c q) * operatorTrace (summandCompression C
        (canonicalIntegratedAction F G hG (restrictedTest F G U finf fs' S) hf' ∘L B)) := by
  rw [summandCompression_restrictedTest_eq_smul U hG hU hUint hii μp μinf Ebad hμU C hC S T hS hT
    finf hfinf fs fs' hfs c hc hf hf' B, operatorTrace_smul_any]

end Adelic

end Langlands.TraceFormula
