import Langlands.TraceFormula.TwistedDiscrete.CuspidalTraceCount
import Langlands.Global.AdelicL2CuspidalDiscreteDecomposition

/-! # Counting discrete eigenrows across orthogonal summands -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set Metric
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis
open Langlands.Global.RestrictionSplitCentre
open scoped InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
variable {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  {C C' : ℝ} {b b' : ℕ}

theorem EigenrowBoundOn.nonneg (h : EigenrowBoundOn hs X ρ U S C b) : 0 ≤ C := by
  have he : Orthonormal ℂ (fun _ : Fin 0 => (0 : E)) :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  simpa using h 1 le_rfl (Fin 0) _ he (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

/-- The same bound controls the dimension spanned by any finite family of
low-energy rows, without an orthonormality assumption. -/
theorem EigenrowBoundOn.span (h : EigenrowBoundOn hs X ρ U S C b)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {R : ℝ} (hR : 1 ≤ R) {I : Type} [Fintype I]
    (v : I → E) (hv : ∀ i, v i ∈ S)
    (hl : ∀ i, ∃ s : ℂ, ‖s‖ ≤ R ∧ v i ∈ discreteEigenblock hs X ρ U s) :
    (Module.finrank ℂ (Submodule.span ℂ (Set.range v)) : ℝ) ≤ C * R ^ b := by
  classical
  choose s hsR he using hl
  let T := Set.range s
  let w (a : T) (i : {i // s i = a.val}) := v i.val
  let W (a : T) := Submodule.span ℂ (Set.range (w a))
  have hfin (a : T) : FiniteDimensional ℂ (W a) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW (a : T) : W a ≤ S ⊓ discreteEigenblock hs X ρ U a.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨hv i.val, i.property ▸ he i.val⟩
  have ho : Pairwise fun a a' : T => W a ⟂ W a' := fun a a' hne =>
    (discreteEigenblock_orthogonal (hs := hs) (X := X) (U := U) hρ
      (Subtype.val_injective.ne hne)).mono ((hW a).trans inf_le_right) ((hW a').trans inf_le_right)
  let e (a : T) := stdOrthonormalBasis ℂ (W a)
  let J := Σ a : T, Fin (Module.finrank ℂ (W a))
  let u (j : J) := (e j.1 j.2 : E)
  have hu : Orthonormal ℂ u :=
    (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal
      (fun a => (e a).orthonormal)
  have hval (a : T) : ‖a.val‖ ≤ R := by
    obtain ⟨i, hi⟩ := a.property
    rw [← hi]
    exact hsR i
  have hc := h R hR J u hu (fun j => (hW j.1 (e j.1 j.2).property).1)
    (fun j => ⟨j.1.val, hval j.1, (hW j.1 (e j.1 j.2).property).2⟩)
  have hle : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let a : T := ⟨s i, Set.mem_range_self _⟩
    have hm : v i ∈ W a := Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
    have hsum := congrArg Subtype.val ((e a).sum_repr' ⟨v i, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    change (∑ j, _ • (e a j : E)) = v i at hsum
    rw [← hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show (e a j : E) ∈ Set.range u from ⟨⟨a, j⟩, rfl⟩))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact le_trans (Nat.cast_le.mpr ((Submodule.finrank_mono hle).trans
    (finrank_range_le_card (R := ℂ) u))) hc

/-- A bound for each summand implies a bound for the discrete part. The
projection is taken onto a closed invariant subspace of that part. -/
theorem EigenrowBoundOn.combine [CompleteSpace S] (h : EigenrowBoundOn hs X ρ U S C b)
    (h' : EigenrowBoundOn hs X ρ U Sᗮ C' b') (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (hle : S ≤ discretePart ρ) :
    EigenrowBound hs X ρ U (C + C') (max b b') := by
  intro R hR I _ e he hl
  let v (i : I) := S.starProjection (e i)
  let w (i : I) := e i - v i
  let W := discreteEigenblock hs X ρ U
  have hp (i : I) (s : ℂ) (hi : e i ∈ W s) : v i ∈ W s := by
    have hy : SmoothEigenrow hs X ρ (e i) s := hi.2
    refine ⟨⟨hle (S.starProjection_apply_mem _), fun g hg => ?_⟩, hy.starProjection hρ hS⟩
    dsimp only [v]
    rw [← starProjection_map_comm ρ hρ hS, hi.1.2 g hg]
  have hv := h.span hρ hR v (fun _ => S.starProjection_apply_mem _) (fun i => by
    obtain ⟨s, hsR, hi⟩ := hl i
    exact ⟨s, hsR, hp i s hi⟩)
  have hw := h'.span hρ hR w (fun _ => S.sub_starProjection_mem_orthogonal _) (fun i => by
    obtain ⟨s, hsR, hi⟩ := hl i
    exact ⟨s, hsR, (W s).sub_mem hi (hp i s hi)⟩)
  let A := Submodule.span ℂ (Set.range v)
  let B := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ A := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ B := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hm (i : I) : e i ∈ A ⊔ B := Submodule.mem_sup.mpr
    ⟨v i, Submodule.subset_span (Set.mem_range_self i),
      w i, Submodule.subset_span (Set.mem_range_self i), add_sub_cancel _ _⟩
  have ho : Orthonormal ℂ (fun i => (⟨e i, hm i⟩ : ↥(A ⊔ B : Submodule ℂ E))) := he
  calc
    _ ≤ ((Module.finrank ℂ A + Module.finrank ℂ B : ℕ) : ℝ) := Nat.cast_le.mpr
      (ho.linearIndependent.fintype_card_le_finrank.trans
        (Submodule.finrank_add_le_finrank_add_finrank A B))
    _ ≤ C * R ^ b + C' * R ^ b' := by rw [Nat.cast_add]; exact add_le_add hv hw
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) h.nonneg)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) h'.nonneg)

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus
variable (hG : IsConnectedReductive G)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG

/-- Polynomial counting restricted to the residual spectrum. Membership in a
discrete eigenblock already requires membership in the discrete part. -/
def ResidualCount (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d) :
    Prop :=
  ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∃ (C : ℝ) (b : ℕ),
    EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U (Cusp)ᗮ C b


theorem cuspidal_le_discretePart : (Cusp) ≤ discretePart π₀ := by
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  obtain ⟨s, hs', -, hd, -⟩ :=
    canonicalFullAEL2CuspidalDiscreteDecomposition F G parabolicDynamic hG
  rw [← hd]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply sSup_le
  intro P hp
  obtain ⟨-, hne, hcl, hi, hir⟩ := hs' P hp
  exact le_discretePart π₀ ⟨hcl, hne, hi, hir⟩

variable {hG}

/-- The residual estimate supplies a single pair of level-dependent bounds
valid for the ordinary action and all normalized central twists. -/
theorem ResidualCount.bounds (h : ResidualCount hG hs X)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : OpenSubgroup Hf → ℝ) (b : OpenSubgroup Hf → ℕ),
      ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
        EigenrowBound hs (normOneTangent hs hG ∘ X) π₀ U (C U) (b U) ∧
        ∀ (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
          (B : Datum hG A), EigenrowBound hs (normOneTangent hs hG ∘ X) B.action U (C U) (b U) := by
  classical
  have : CompleteSpace (Cusp) :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
      parabolicDynamic hG).completeSpace_coe
  have hc (U : OpenSubgroup Hf) : ∃ (C : ℝ) (b : ℕ), IsCompact (U : Set Hf) →
      EigenrowBound hs (normOneTangent hs hG ∘ X) π₀ U C b := by
    by_cases hU : IsCompact (U : Set Hf)
    · obtain ⟨C, b, -, h₁, -⟩ := exists_cuspidalEigenrowBound.{0} hG hU hs hX
      obtain ⟨C', b', h₂⟩ := h U hU
      refine ⟨_, _, fun _ => h₁.combine h₂ (norm_canonicalL2RightAction hG) ?_
        (cuspidal_le_discretePart hG)⟩
      exact fun a _ hx => (canonicalFullAEL2CuspidalSubrepresentation F G
        centralSplitTorusCharacter parabolicDynamic hG).apply_mem_toSubmodule a hx
    · exact ⟨0, 0, fun hu => (hU hu).elim⟩
  choose C b hb using hc
  refine ⟨C, b, fun U hU => ⟨hb U hU, ?_⟩⟩
  intro A _ _ _ B R hR I _ e he hel
  apply hb U hU R hR I e he
  intro i
  obtain ⟨s, hsR, hy⟩ := hel i
  exact ⟨s, hsR, B.discreteEigenblock_le hU (fun j => normOneTangent_direction hs hG (X j)) s hy⟩

variable {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}

/-- Ordinary counted spectrum obtained from residual counting. -/
def ResidualCount.canonicalSpectrum (h : ResidualCount hG hs X)
    (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set (InfiniteAdelicGroupPoints F G))) : CountedDiscreteSpectrum hs π₀ :=
  hX.countedSpectrum hG hK (norm_canonicalL2RightAction hG)
    (fun y => (continuous_canonicalL2RightAction_orbit hG y).comp (ofInfinite F G).continuous)
    (ResidualCount.bounds.{0} h hX.1).choose (ResidualCount.bounds.{0} h hX.1).choose_spec.choose
    (fun U hU => ((ResidualCount.bounds.{0} h hX.1).choose_spec.choose_spec U hU).1)

universe u
variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- Normalized twisted counted spectrum obtained from ordinary residual counting. -/
def ResidualCount.countedSpectrum (h : ResidualCount hG hs X)
    (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set (InfiniteAdelicGroupPoints F G))) (B : Datum hG A) :
    CountedDiscreteSpectrum hs B.action :=
  hX.countedSpectrum hG hK B.norm_action
    (fun y => ((continuous_subtype_val.comp B.continuous_ξ).smul
      (continuous_canonicalL2RightAction_orbit hG y)).comp (ofInfinite F G).continuous)
    (ResidualCount.bounds.{u} h hX.1).choose (ResidualCount.bounds.{u} h hX.1).choose_spec.choose
    (fun U hU => ((ResidualCount.bounds.{u} h hX.1).choose_spec.choose_spec U hU).2 A B)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
