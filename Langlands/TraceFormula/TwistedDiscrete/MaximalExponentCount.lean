import Langlands.TraceFormula.TwistedDiscrete.MaximalGridTrace

/-! # Counting normalized exponents in a maximal height variable -/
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
open Module

/-- Distinct normalized rates, with zero polynomials discarded. -/
def IsRateExpansion (u : ℝ → ℂ) (r : Finset ℂ) (p : ℂ → Polynomial ℂ) : Prop :=
  (∀ z ∈ r, p z ≠ 0) ∧ ∀ t : ℝ, u t = expPolynomial r id p t

/-- Restriction to a line followed by collection of equal exponents. -/
theorem exists_rateExpansion {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {u : V → ℂ} (hu : IsPolyExpWithin B l u) (v : V) :
    ∃ r p, IsRateExpansion (fun t => u (t • v)) r p := by
  obtain ⟨m, lam, d, P, _, hP, _, he⟩ := hu
  choose q _ hq using fun i => PolyExpLimit.exists_line_poly (hP i) 0 v
  let z (i : Fin m) := lam i v
  let s := Finset.univ.image z
  let p (a : ℂ) := ∑ i ∈ Finset.univ.filter (fun i => z i = a), q i
  refine ⟨s.filter (fun a => p a ≠ 0), p, fun a ha => (Finset.mem_filter.mp ha).2, fun t => ?_⟩
  simp only [expPolynomial, id_eq, he]
  have hs : ∀ i ∈ Finset.univ, z i ∈ s := fun i hi => Finset.mem_image_of_mem z hi
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ s) ?_).trans ?_
  · intro a ha h
    have hzero : p a = 0 := by simpa [ha] using h
    simp [hzero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [p, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, ← hq, zero_add, map_smul, Complex.real_smul, mul_comm]

/-- Pull back a joint list of allowed rates and degrees along a real coordinate.
The dimension is bounded by the total multiplicity even if some rates are absent
from an individual function. -/
theorem exists_rateSpace {B : Type*} (y : B → ℝ) (S : Finset ℂ) (d : ℂ → ℕ) :
    ∃ W : Submodule ℂ (B → ℂ), FiniteDimensional ℂ W ∧
      finrank ℂ W ≤ ∑ z ∈ S, (d z + 1) ∧
      ∀ (u : ℝ → ℂ) (r : Finset ℂ) (p : ℂ → Polynomial ℂ), IsRateExpansion u r p →
        (∀ z ∈ r, z ∈ S ∧ (p z).natDegree ≤ d z) → (u ∘ y) ∈ W := by
  let I := (z : S) × Fin (d z.val + 1)
  let b (i : I) (x : B) := Complex.exp (y x * i.1.val) * (y x : ℂ) ^ i.2.val
  let W := Submodule.span ℂ (Set.range b)
  refine ⟨W, FiniteDimensional.span_of_finite _ (Set.finite_range b),
    (finrank_range_le_card (R := ℂ) b).trans_eq ?_, ?_⟩
  · simp only [I, Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun z => d z + 1)
  intro u r p hu hp
  have he : u ∘ y = ∑ z ∈ r, fun x => Complex.exp (y x * z) * (p z).eval (y x : ℂ) := by
    funext x
    simp only [Function.comp_apply, hu.2, expPolynomial, Finset.sum_apply, id_eq]
  rw [he]
  refine Submodule.sum_mem _ fun z hz => ?_
  let a : S := ⟨z, (hp z hz).1⟩
  have hv : (fun x : B => Complex.exp (y x * z) * (p z).eval (y x : ℂ)) =
      ∑ k : Fin (d z + 1), (p z).coeff k.val • b ⟨a, k⟩ := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp z hz).2), Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, b, a]
    ring
  rw [hv]
  exact Submodule.sum_mem W fun k _ => W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
open Langlands.QuotientIntegration

variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)

/-- The normalized constant term along the diagonal of the coroot chart.
For a maximal parabolic this line exhausts the chart. -/
def corootLineProfile (ψ : A → ℂ) (g : A) (t : ℝ) : ℂ :=
  let c : fam.relativeSimpleRoots Q → ℝ := fun _ => t
  Real.sqrt (fam.relativeSplitCoordinateDensity Q c).toReal • ψ (fam.relativeSplitAdelicPoint Q c * g)

/-- Automorphy provides a distinct-rate expansion separately at each base point. -/
theorem RepresentsEigenrow.rateExpansion {x : E} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (hf : RepresentsEigenrow 𝓓 X U x s f)
    (hI : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) 𝓓.K)
    (hM : ∀ Q : Langlands.Global.StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) (g : A) :
    ∃ r p, IsRateExpansion (corootLineProfile fam Q (fam.constantTerm Q (evaluate F G f.val)) g) r p := by
  obtain ⟨_, B, l, _, hu⟩ := hf.relative_modes fam Q hI hM
  have h := hu _ (relativeHeightModes.mem fam Q _ g)
  unfold corootLineProfile
  simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
    exists_rateExpansion h (fun _ => 1)

/-- A common bound on the sum of maximal multiplicities in each spectral window.
The individual expansions may depend on the row and the adelic point. -/
def HasJointExponentBound (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
    (X : Fin n → smoothModel F D.d) (U : OpenSubgroup Hf) : Prop :=
  let π := canonicalL2RightAction F G centralSplitTorusCharacter D.hG
  let H := normOneTangent D.hsmooth D.hG ∘ X
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ (S : Finset ℂ) (d : ℂ → ℕ), ((∑ z ∈ S, (d z + 1) : ℕ) : ℝ) ≤ C * R ^ k ∧
      ∀ (s : ℝ) (x : E) (f : FinitePlotSmoothRationalFunctions F G),
        ‖(s : ℂ)‖ ≤ R → x ∈ discreteEigenblock D.hsmooth H π U s → RepresentsEigenrow D X U x s f →
        ∀ g : A, ∃ r p,
          IsRateExpansion (corootLineProfile fam Q (fam.constantTerm Q (evaluate F G f.val)) g) r p ∧
          ∀ z ∈ r, z ∈ S ∧ (p z).natDegree ≤ d z

/-- In a singleton chart the exponent count bounds the entire joint scalar space. -/
theorem HasJointExponentBound.modes [Unique (fam.relativeSimpleRoots Q)]
    (hm : HasJointExponentBound 𝓓 fam Q X U) : HasJointHeightModes 𝓓 fam Q X U := by
  obtain ⟨C, k, hC, h⟩ := hm
  refine ⟨C, k, hC, fun R hR => ?_⟩
  obtain ⟨S, d, hd, hS⟩ := h R hR
  let y (c : fam.relativeSimpleRoots Q → ℝ) := c default
  obtain ⟨W, hfin, hdim, hw⟩ := exists_rateSpace y S d
  refine ⟨W, hfin, (Nat.cast_le.mpr hdim).trans hd, fun s x f hs hx hf => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨r, p, hu, hp⟩ := hS s x f hs hx hf g
  simp only [SetLike.mem_coe]
  convert hw _ r p hu hp using 1
  funext c
  have he : (fun _ : fam.relativeSimpleRoots Q => y c) = c :=
    funext fun j => congrArg c (Subsingleton.elim _ j)
  simp only [Function.comp_apply, corootLineProfile, he]

/-- Specialization to the standard maximal parabolic omitting `α`. -/
theorem HasJointExponentBound.maximal {α : characterLattice fam.T}
    (ha : α ∈ simpleRelativeRoots fam.i fam.ν)
    (hm : HasJointExponentBound 𝓓 fam (fam.omitSimpleRoot α) X U) :
    HasJointHeightModes 𝓓 fam (fam.omitSimpleRoot α) X U := by
  let B := fam.relativeSimpleRoots (fam.omitSimpleRoot α)
  have he : B = {α} := by
    ext β
    simp only [B, StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter,
      mem_simpleFinset, StandardParabolicFamily.omitSimpleRoot, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_singleton]
    grind
  let : Unique (↥B) :=
    ⟨⟨⟨α, he.symm ▸ Finset.mem_singleton_self α⟩⟩, fun j =>
      Subtype.ext (Finset.mem_singleton.mp (he ▸ j.property))⟩
  exact hm.modes fam _

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
