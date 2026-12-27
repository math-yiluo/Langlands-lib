import Langlands.TraceFormula.GeometricKernel.FamilyComparison
import Langlands.TraceFormula.GeometricKernel.RationalClasses
import Langlands.TraceFormula.GeometricKernel.FixedExpansion

/-! # Integral comparison with the auxiliary rational kernel on regular classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces AdelicSiegelFactors RepresentationGrowth Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => canonicalRationalSubgroup F G
local notation "X" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "J" => Finset (characterLattice D.torus)
local notation "R" => roots b.perm
local notation "U" => familyRelative D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "k" => quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "k'" => quotientRationalDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "I'" => rationalIntegral D.reductive D.maximal D.reflections b D.iwasawa D.restriction

/-- The difference of the two modified diagonals on the canonical quotient. -/
def regularDifference (ω : A →* Circle) (s : Regular θ) (f : A → ℂ) (p : V D.torus) : X → ℂ :=
  k p ω f (regularClass s).val - k' p ω f (regularClass s).val

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 800000 in
/-- On a compact set the relative sums admit bounds uniform in both the
lower parabolic and the truncation parameter. -/
theorem familyRelative_compact_bound (E : Set A) (hE : IsCompact E)
    {N : ℕ} (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) (m : ℕ)
    (L : Index b.perm → A → A → ℂ) (hc : ∀ I, Continuous (Function.uncurry (L I))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : J) (p : V D.torus) (x : A), x ∈ E →
      ‖U Q p L x‖ * adelicHeight F G ρ x ^ m ≤ B := by
  let := indices D.reductive D.maximal b.perm
  let g := fun x => (∑ I, ‖L I x x‖) * adelicHeight F G ρ x ^ m
  have hg : Continuous g := (continuous_finsetSum _ fun I _ =>
    ((hc I).comp (continuous_id.prodMk continuous_id)).norm).mul
      ((continuous_adelicHeight F G ρ hN).pow m)
  obtain ⟨B,hB⟩ := hE.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun Q p x hx => ?_⟩
  refine le_trans (b := g x) ?_ ((le_abs_self _).trans ((hB x hx).trans (le_max_left _ _)))
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (one_le_adelicHeight F G ρ hN x)) m)
  unfold familyRelative
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_relativeCoefficient_le D.reductive D.maximal
    D.reflections b Q I _)

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)
  (C : CompactFactors F G (Standard.unipotentScheme D.i D.ν ∅) (Standard.leviScheme D.i D.ν ∅))
  (hC : C.compactSubgroup = D.K) (T₁ : V D.torus)

local notation "S" => fun Q p => truncatedSiegelSet D.reductive D.maximal D.reflections
  D.iwasawa D.restriction C Q T₁ p
local notation "L₀" => fun ω f o I => kernel D.i D.ν D.reductive (R I) θ ω f o
local notation "L₁" => fun ω f o I => rationalKernel D.reductive D.i D.ν (R I) θ ω f o

include hθ hb hC in
set_option maxHeartbeats 1400000 in
theorem relativeDifference_decay (p : V D.torus) (ω : A →* Circle) (hω : Continuous ω)
    (o : Classes θ) (f : tests F G) (Q : J)
    (hQ : (Q : Set (characterLattice D.torus)) ⊆ simpleRelativeRoots D.i D.ν)
    (N : ℕ) (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hρ : IsClosedSubgroup ρ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S Q p, x ∈ normOneSubgroup F G →
      ‖U Q p (L₀ ω f.val o.val) x - U Q p (L₁ ω f.val o.val) x‖ * adelicHeight F G ρ x ^ m ≤ B := by
  obtain ⟨B,hB,hdec⟩ := relativeDecay orbitPairing siegelSupport kernelGrowthStatement radicalDecay
    F G D.reductive D.torus D.i D.maximal D.ν D.generic D.reflections θ hθ b hb D.K D.iwasawa
    D.restriction C hC N ρ hN hρ f.val f.property T₁ p m
  have hr := (D.coarse_stability b hθ hb (s := o.val) (.inr ⟨o,rfl⟩)).1
  obtain ⟨E,hE,hmem⟩ := rationalRelativeKernel_compact D.reductive D.maximal D.generic
    D.reflections b D.iwasawa D.restriction C hC T₁ hθ hb p (tsupport f.val) f.property.2.1
  obtain ⟨B',hB',hbd⟩ := D.familyRelative_compact_bound b E hE ρ hN m (L₁ ω f.val o.val)
    (fun I => continuous_rationalKernel D.reductive (i := D.i) (ν := D.ν) (θ := θ) (R I) hω
      f.property.1.1 f.property.2.1 o.val)
  refine ⟨B + B',add_nonneg hB hB',fun x hx hn => ?_⟩
  have hpos := pow_nonneg (zero_le_one.trans (one_le_adelicHeight F G ρ hN x)) m
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hpos).trans ?_
  rw [add_mul]
  refine add_le_add (hdec ω o.val hr Q hQ x hx hn) ?_
  by_cases he : U Q p (L₁ ω f.val o.val) x = 0
  · rwa [he,norm_zero,zero_mul]
  exact hbd Q p x (hmem ω f.val (Set.Subset.refl _) o.val Q hQ x hx hn he)

include hθ hb in
set_option maxHeartbeats 2600000 in
/-- Uniform deep-chamber comparison for all regular classes, all admissible
characters and all tests. The quotient measure is the canonical one. -/
theorem integrated_regular :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    ∀ (s : Regular θ) (f : tests F G),
    Integrable (D.regularDifference b ω s f.val p) dm ∧
    (∫ q, D.regularDifference b ω s f.val p q ∂dm) = 0 ∧
    Integrable (k' p ω f.val (regularClass s).val) dm ∧
    D.integrated b ω (regularClass s).val f.val p = I' p ω f.val (regularClass s).val := by
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hcomp⟩ := integral_sub_normOneFamily D.reductive D.maximal D.generic D.reflections
    b D.iwasawa D.restriction C₀ T₀ hCK hcov hrel
  refine ⟨c,?_⟩
  intro p hp ω hω hΓ hZ s f
  let o := regularClass s
  have ho : o.val = Set.univ ∨ ∃ O : Classes θ, o.val = O.val := .inr ⟨o,rfl⟩
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb ho
  have hf := f.property.1.1
  have hc := f.property.2.1
  let L := L₀ ω f.val o.val
  let L' := L₁ ω f.val o.val
  have hv := hcomp p (fun a ha => hp ⟨a,ha⟩) L L'
    (continuous_kernel D.reductive D.maximal D.generic b hb hω hΓ hZ hf hc hr)
    (fun I => continuous_rationalKernel D.reductive (i := D.i) (ν := D.ν) (θ := θ) (R I) hω hf hc o.val)
    (parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hΓ hZ hf hc hr htw)
    (fun I _ ht y => rationalKernel_mul D.reductive D.maximal D.generic b hb I o hΓ ht y y)
    (D.relativeDifference_decay b hθ hb C₀ hCK T₀ p ω hω o f)
    (fun Q hQ hF => constantTerm_siegelRelative_regular D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction C₀ T₀ p Q hQ hF hθ hb hω hΓ hZ hf hc s)
  let : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  let K₁ := normOneFamily D.reductive D.maximal D.reflections b D.iwasawa D.restriction p
  have hdiag := (rationalDiagonal_descent D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb p ω hω hΓ hZ f.val hf hc o).2.2
  have heq : D.regularDifference b ω s f.val p ∘ e = K₁ L - K₁ L' := by
    funext q
    have hx : e q = LeftCosetSpace.mk H q.out.val := by
      change canonicalNormOneQuotientHomeomorph F G D.reductive q = _
      rw [coe_canonicalNormOneQuotientHomeomorph]
      exact (congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
        (canonicalRestrictionComponent F G)) (Quotient.out_eq q)).symm
    change k p ω f.val o.val (e q) - k' p ω f.val o.val (e q) = _
    rw [hx,D.quotientDiagonal_mk b hθ hb hω hΓ hZ ho f,hdiag]
    rfl
  have hdiff : Integrable (D.regularDifference b ω s f.val p) dm :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (heq.symm ▸ hv.1)
  have hz : (∫ q, D.regularDifference b ω s f.val p q ∂dm) = 0 := by
    rw [← he.integral_comp' (D.regularDifference b ω s f.val p)]
    change (∫ q, (D.regularDifference b ω s f.val p ∘ e) q ∂dm₁) = 0
    rw [heq]
    exact hv.2
  have hi := (D.integrated_polynomial b hθ hb hω hΓ hZ ho f).1 p
  have hi' : Integrable (k' p ω f.val o.val) dm := by
    change Integrable (k p ω f.val o.val - k' p ω f.val o.val) dm at hdiff
    simpa only [sub_sub_cancel] using hi.sub hdiff
  refine ⟨hdiff,hz,hi',sub_eq_zero.mp ?_⟩
  exact (integral_sub hi hi').symm.trans hz

end Langlands.TraceFormula.Ordinary.Truncation.Data
