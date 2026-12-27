import Langlands.TraceFormula.GeometricKernel.RationalDiagonal
import Langlands.TraceFormula.GeometricKernel.SiegelRadical
import Langlands.TraceFormula.GeometricKernel.RelativeIntegral
import Langlands.TraceFormula.GeometricKernel.ClassStabilityProof
import Langlands.Global.ArthurTruncationConstantTerm
import Langlands.Global.CuspidalTestExpansion.StabilizerTransitivity

/-! # Comparison of the two relative kernels after radical averaging -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "R" => roots b.perm

open Endoscopy.SimultaneousTransfer

attribute [local instance] RadicalDecayProof.isClosed_radical

/-- The relative summand including the common projected Siegel indicator. -/
def siegelRelative
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (T₁ p : V T) (Q : Finset (characterLattice T)) (L : Index b.perm → A → A → ℂ) (x : A) : ℂ :=
  (siegelIndicator hG hi D hK hρ C Q T₁ p x : ℂ) * familyRelative hG hi D b hK hρ Q p L x

omit [Mono i.hom.hom.left] in
include hG in
theorem continuous_rationalKernel (J : Set (characterLattice T)) {ω : A →* Circle}
    (hω : Continuous ω) {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (s : Set A) :
    Continuous (Function.uncurry (rationalKernel hG i ν J θ ω f s)) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have ht : Endoscopy.Truncation.KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  obtain ⟨B,hB,hs⟩ := ht.support
  let τ := adelicPointsIso F θ
  have h := ParabolicDescent.summable_continuous_rationalSum (s := s) (θ := τ)
    (parabolic_le_rational i ν J) hω ht.continuous
    (fun _ _ hL hM => Endoscopy.Truncation.KernelFinitenessProof.finite_support hG hB hs τ.continuous hL hM)
  exact h.2.comp (show Continuous (fun v : A × A => (v.1,v.2,(1 : A))) from
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

include hi hν in
set_option maxHeartbeats 1100000 in
/-- Once averaged over the larger radical of `Q`, the rational and
integrated entries at any twisted parabolic above `Q` agree. -/
theorem lower_average_regular (hθ : FixesPair i ν θ) (hb : b.Transports)
    {ω : A →* Circle} (hω : Continuous ω) (hΓ : ∀ g ∈ Γ, ω g = 1)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (s : Regular θ)
    (I : Index b.perm) {Q : Set (characterLattice T)} (hle : Q ⊆ R I) (x : A) :
    constantTerm F i ν Q (fun y => kernel i ν hG (R I) θ ω f (regularClass s).val y y) x =
    constantTerm F i ν Q (fun y => rationalKernel hG i ν (R I) θ ω f (regularClass s).val y y) x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let φ := fun y => rationalKernel hG i ν (R I) θ ω f (regularClass s).val y y
  have hφ : Continuous φ := (continuous_rationalKernel hG (i := i) (ν := ν) (θ := θ) (R I) hω hf hc
    (regularClass s).val).comp (continuous_id.prodMk continuous_id)
  have he : (fun y => kernel i ν hG (R I) θ ω f (regularClass s).val y y) =
      constantTerm F i ν (R I) φ := by
    funext y
    exact (kernel_regularClass hG hi hν b hb I hf hc hω hθ s y y).2.symm
  rw [he]
  have hI := roots_subset b.perm I
  let := RadicalDecayProof.compactSpace_radical i ν hG hi hν hI
  let := RadicalDecayProof.compactSpace_radical i ν hG hi hν (hle.trans hI)
  have := Standard.isClosedSubgroup_unipotentHom i ν (R I)
  have := Standard.isClosedSubgroup_unipotentHom i ν Q
  refine Global.subgroupConstantTerm_subgroupConstantTerm_of_le
    (Standard.unipotentHom i ν (R I)) (Standard.unipotentHom i ν Q)
    (Idempotence.unipotentRange_le hG hi hν hle hI)
    (Idempotence.unipotentRange_isNormalizedBy hG hi hν hle hI) φ hφ ?_ x
  intro n hn y
  have ht := ExpansionProof.parabolic_mono hG hi hν hle hI (lattice_mem_parabolic i ν Q ⟨n,hn⟩)
  exact rationalKernel_mul hG hi hν b hb I (regularClass s) hΓ ht y y

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ p : V T) (Q : Finset (characterLattice T))
  (hQ : (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)
  (hF : ∀ n : unipotent i ν Q, ∀ x, siegelIndicator hG hi D hK hρ C Q T₁ p (n.val * x) =
    siegelIndicator hG hi D hK hρ C Q T₁ p x)

local notation "W" => siegelRelative hG hi D b hK hρ C T₁ p Q
local notation "dq" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν Q)
local notation "Y" => LeftCosetSpace (lattice i ν Q)

include hν hQ hF in
set_option maxHeartbeats 1200000 in
/-- The entire relative term has a convergent constant term. Only entries
indexed by twisted parabolics containing `Q` occur in the computation. -/
theorem constantTerm_siegelRelative (L : Index b.perm → A → A → ℂ)
    (hc : ∀ I, Continuous (Function.uncurry (L I)))
    (hiL : ∀ I, ∀ t ∈ parabolic i ν (R I), ∀ y, L I (t * y) (t * y) = L I y y) (x : A) :
    HasConstantTerm F i ν Q (W L) x ∧
    constantTerm F i ν Q (W L) x = W (fun I y _ => constantTerm F i ν Q (fun z => L I z z) y) x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := indices hG hi b.perm
  let z := (siegelIndicator hG hi D hK hρ C Q T₁ p x : ℂ)
  let c := fun I => (-1 : ℂ) ^ exponent b.perm I *
    (relativeCoefficient hG hi D b Q I (height hi hK hρ x - p) : ℂ)
  let u := fun q : Y => q.out.val * x
  let g := fun I (q : Y) => L I (u q) (u q)
  have hint (I) : Integrable (fun q => c I * g I q) dq := by
    by_cases hle : (Q : Set (characterLattice T)) ⊆ R I
    · have hcont : Continuous (fun y => L I y y) := (hc I).comp (continuous_id.prodMk continuous_id)
      have hloc : IsLocallyBoundedInvariant (parabolicRationalImage (Standard.parabolicHom i ν Q))
          (fun y => L I y y) := by
        refine ⟨hcont.measurable,fun _ hB => hB.exists_bound_of_continuousOn hcont.continuousOn,?_⟩
        intro t ht y
        exact hiL I t (ExpansionProof.parabolic_mono hG hi hν hle (roots_subset b.perm I)
          ((ExpansionProof.mem_parabolic_iff _ _).mpr ht)) y
      have hg : Integrable (g I) dq := hasConstantTerm_of_locallyBoundedInvariant hG hi hν hQ hloc x
      exact hg.const_mul _
    · simp [c,relativeCoefficient,hle]
  have he : (fun q => W L (u q)) = fun q => z * ∑ I, c I * g I q := by
    funext q
    simp only [siegelRelative, familyRelative, u, hF q.out,
      Idempotence.height_radical_mul hG hi hν hK hρ hQ q.out]
    rfl
  constructor
  · change Integrable (fun q => W L (u q)) dq
    rw [he]
    exact (integrable_finsetSum _ fun I _ => hint I).const_mul _
  change (∫ q, W L (u q) ∂dq) = z * ∑ I, c I * (∫ q, g I q ∂dq)
  rw [he,integral_const_mul,integral_finsetSum _ fun I _ => hint I]
  simp only [integral_const_mul]

include hν hQ hF in
set_option maxHeartbeats 1600000 in
/-- On a regular class the two full relative terms have the same constant
term along the lower parabolic, including the common truncation factors. -/
theorem constantTerm_siegelRelative_regular (hθ : FixesPair i ν θ) (hb : b.Transports)
    {ω : A →* Circle} (hω : Continuous ω) (hΓ : ∀ g ∈ Γ, ω g = 1) (hZ : ∀ g ∈ Z, ω g = 1)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (s : Regular θ) (x : A) :
    let L := fun I => kernel i ν hG (R I) θ ω f (regularClass s).val
    let L' := fun I => rationalKernel hG i ν (R I) θ ω f (regularClass s).val
    HasConstantTerm F i ν Q (W L) x ∧ HasConstantTerm F i ν Q (W L') x ∧
      constantTerm F i ν Q (W L) x = constantTerm F i ν Q (W L') x := by
  intro L L'
  have hr := fun I => classStability jordan F G hG T i hi ν hν θ hθ b hb I (regularClass s)
  have hs := ((jordan F G hG θ).2.2 (regularClass s)).2.2
  have h₁ := constantTerm_siegelRelative hG hi hν D b hK hρ C T₁ p Q hQ hF L
    (continuous_kernel hG hi hν b hb hω hΓ hZ hf hc hr)
    (parabolic_kernel_invariance hG hi hν b hb hω hΓ hZ hf hc hr hs) x
  have h₂ := constantTerm_siegelRelative hG hi hν D b hK hρ C T₁ p Q hQ hF L'
    (fun I => continuous_rationalKernel hG (i := i) (ν := ν) (θ := θ) (R I) hω hf hc _)
    (fun I _ ht y => rationalKernel_mul hG hi hν b hb I (regularClass s) hΓ ht y y) x
  refine ⟨h₁.1,h₂.1,h₁.2.trans (Eq.trans ?_ h₂.2.symm)⟩
  let := indices hG hi b.perm
  unfold siegelRelative familyRelative
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro I _
  by_cases hle : (Q : Set (characterLattice T)) ⊆ R I
  · exact congrArg (_ * ·) (lower_average_regular hG hi hν b hθ hb hω hΓ hf hc s I hle x)
  · simp [relativeCoefficient,hle]

end Langlands.TraceFormula.GeometricKernel.Adelic
