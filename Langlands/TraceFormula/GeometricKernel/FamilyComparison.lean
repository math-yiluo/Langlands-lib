import Langlands.TraceFormula.GeometricKernel.NormOnePeriod
import Langlands.TraceFormula.GeometricKernel.CutoffBoundsProof

/-! # Integral comparison for two families of geometric kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic
  RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "X" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "J" => Finset (characterLattice T)
local notation "Δ" => simpleFinset ν hG hi
local notation "P" => fun I => parabolic i ν (roots b.perm I)
local notation "R" => familyRelative hG hi D b hK hρ
local notation "𝓛" => Index b.perm → A → A → ℂ

/-- Evaluation of the modified diagonal on norm-one representatives. -/
def normOneFamily (p : V T) (L : 𝓛) (q : X) : ℂ :=
  familyDiagonal hG hi D b hK hρ p L q.out.val

include hν in
theorem measurable_familyRelative (Q : J) (p : V T) (L : 𝓛)
    (hc : ∀ I, Continuous (Function.uncurry (L I))) : Measurable (R Q p L) := by
  let := indices hG hi b.perm
  unfold familyRelative
  refine Finset.measurable_sum _ fun I _ => (measurable_const.mul ?_).mul
    ((hc I).measurable.comp (measurable_id.prodMk measurable_id))
  by_cases hle : (Q : Set (characterLattice T)) ⊆ roots b.perm I
  · simp only [relativeCoefficient, ite_eq_left hle, Int.cast_mul]
    exact (measurable_tau_relative hG hi D hK hρ Q (roots_subset b.perm I) p).mul
      (CutoffBoundsProof.measurable_cut hG hi hν D hK hρ b.perm I p)
  · simp only [relativeCoefficient, ite_eq_right hle]
    exact measurable_const

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ : V T)
local notation "W" => siegelRelative hG hi D b hK hρ C T₁
local notation "S" => fun Q p => truncatedSiegelSet hG hi D hK hρ C Q T₁ p
local notation "k" => normOneFamily hG hi D b hK hρ

attribute [local instance] RadicalDecayProof.isClosed_radical

private theorem constantTerm_sub_zero {Q : J} {u v : A → ℂ} {x : A}
    (hu : HasConstantTerm F i ν Q u x) (hv : HasConstantTerm F i ν Q v x)
    (he : constantTerm F i ν Q u x = constantTerm F i ν Q v x) :
    constantTerm F i ν Q (u - v) x = 0 := by
  let g := fun (q : LeftCosetSpace (lattice i ν Q)) => q.out.val * x
  let dq := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν Q)
  change (∫ q, u (g q) - v (g q) ∂dq) = 0
  exact (integral_sub (f := u ∘ g) (g := v ∘ g) hu hv).trans (sub_eq_zero.mpr he)

include hν in
set_option maxHeartbeats 2200000 in
/-- Compare two modified diagonals in a common deep chamber. The analytic
assumptions concern the difference on each truncated Siegel set and the
two lower radical averages. -/
theorem integral_sub_normOneFamily [IsAffine G.X.left] (hC : C.compactSubgroup = K)
    (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hpart : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ L L' : 𝓛,
    (∀ I, Continuous (Function.uncurry (L I))) →
    (∀ I, Continuous (Function.uncurry (L' I))) →
    (∀ I, ∀ t ∈ P I, ∀ y, L I (t * y) (t * y) = L I y y) →
    (∀ I, ∀ t ∈ P I, ∀ y, L' I (t * y) (t * y) = L' I y y) →
    (∀ Q : J, (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
      ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup ρ →
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S Q p, x ∈ H →
        ‖R Q p L x - R Q p L' x‖ * adelicHeight F G ρ x ^ m ≤ B) →
    (∀ Q : J, (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
      (∀ n : unipotent i ν Q, ∀ y, siegelIndicator hG hi D hK hρ C Q T₁ p (n.val * y) =
        siegelIndicator hG hi D hK hρ C Q T₁ p y) →
      ∀ x : A, HasConstantTerm F i ν Q (W p Q L) x ∧ HasConstantTerm F i ν Q (W p Q L') x ∧
        constantTerm F i ν Q (W p Q L) x = constantTerm F i ν Q (W p Q L') x) →
    Integrable (k p L - k p L') μ ∧ ∫ q, (k p L - k p L') q ∂μ = 0 := by
  obtain ⟨c₁,h₁⟩ := familyExpansion hG hi hν D b hK hρ C T₁ hC hcov hpart
  obtain ⟨c₂,h₂⟩ := siegelIndicator_radical hG hi hν D hK hρ C T₁ hC hcov hpart
  refine ⟨max c₁ c₂,?_⟩
  intro p hp L L' hc hc' hiL hiL' hdec hct
  have hx := h₁ p (fun α hα => (le_max_left _ _).trans (hp α hα))
  have hF := h₂ p (fun α hα => (le_max_right _ _).trans (hp α hα))
  obtain ⟨hW,he⟩ := hx L hiL
  obtain ⟨hW',he'⟩ := hx L' hiL'
  let VQ := fun Q : J => normOnePeriod i ν Q (W p Q L - W p Q L')
  have hV (Q : J) (hQ : Q ∈ (Δ).powerset) : Integrable (VQ Q) μ ∧ (∫ q, VQ Q q ∂μ) = 0 := by
    have hroots : (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hQ ha)
    obtain ⟨hm,hn⟩ := hF Q (Finset.mem_powerset.mp hQ)
    have hm₁ := hm.mul (measurable_familyRelative hG hi hν D b hK hρ Q p L hc)
    have hm₂ := hm.mul (measurable_familyRelative hG hi hν D b hK hρ Q p L' hc')
    refine integral_normOnePeriod_zero hG hi hν hroots («W» := W p Q L - W p Q L')
      (hm₁.sub hm₂) (fun a ha y => congrArg₂ (· - ·) (hW Q hQ a ha y) (hW' Q hQ a ha y))
      (S Q p) ?_ ?_ ?_
    · intro y hy
      by_contra hmiss
      have hn' : ¬ ∃ a ∈ parabolicRationalImage (Standard.parabolicHom i ν Q), a * y ∈ S Q p := by
        rintro ⟨a,ha,h⟩
        exact hmiss ⟨a,(ExpansionProof.mem_parabolic_iff _ _).mpr ha,h⟩
      exact hy (by simp [siegelRelative, siegelIndicator, ite_eq_right hn'])
    · intro N ρ hN hρ' m
      obtain ⟨B,hB,hb⟩ := hdec Q hroots N ρ hN hρ' m
      refine ⟨B,hB,fun x hx hn => ?_⟩
      have hone : siegelIndicator hG hi D hK hρ C Q T₁ p x = 1 :=
        ite_eq_left ⟨1,Subgroup.one_mem _,by rwa [one_mul]⟩
      simpa only [Pi.sub_apply,siegelRelative,hone,Int.cast_one,one_mul] using hb x hx hn
    · intro x
      obtain ⟨hu,hv,heq⟩ := hct Q hroots hn x.val
      exact constantTerm_sub_zero hu hv heq
  have heq : k p L - k p L' = fun q => ∑ Q ∈ (Δ).powerset, VQ Q q := by
    funext q
    rw [Pi.sub_apply,normOneFamily,normOneFamily,(he q.out.val).2,(he' q.out.val).2,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact (Summable.tsum_sub (summable_of_hasFiniteSupport ((he q.out.val).1 Q hQ))
      (summable_of_hasFiniteSupport ((he' q.out.val).1 Q hQ))).symm
  rw [heq]
  refine ⟨integrable_finsetSum _ fun Q hQ => (hV Q hQ).1,?_⟩
  rw [integral_finsetSum _ (fun Q hQ => (hV Q hQ).1)]
  exact Finset.sum_eq_zero (fun Q hQ => (hV Q hQ).2)

end Langlands.TraceFormula.GeometricKernel.Adelic
