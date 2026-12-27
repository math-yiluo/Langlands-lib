import Langlands.TraceFormula.GeometricKernel.RegularKernel
import Langlands.TraceFormula.GeometricKernel.SiegelSupportProof
import Langlands.TraceFormula.GeometricKernel.OrbitPairingProof
import Langlands.TraceFormula.GeometricKernel.RelativeDecayProof

/-! # Exact cancellation in the signed rational kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) {θ : G ≅ G}

local notation "A" => AdelicGroupPoints F G
local notation "τ" => adelicPointsIso F θ

section Support

variable (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)
  (s : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G)

private theorem exists_of_rationalKernel_ne_zero (J : Set (characterLattice T))
    (h : rationalKernel hG i ν J θ ω f s x x ≠ 0) :
    ∃ d ∈ parabolic i ν J, average hG f (x⁻¹ * d * τ x) ≠ 0 := by
  by_contra! hz
  apply h
  unfold rationalKernel rationalSum
  refine (tsum_congr fun d => ?_).trans tsum_zero
  apply Set.indicator_apply_eq_zero.mpr
  intro _
  rw [one_mul]
  exact mul_eq_zero_of_right _ (hz _ d.property)

/-- If all contributing rational points already lie in a smaller parabolic,
the rational kernels agree, for an arbitrary selection of rational points. -/
theorem rationalKernel_eq_of_support {R J : Set (characterLattice T)}
    (hle : parabolic i ν R ≤ parabolic i ν J)
    (hs : ∀ d ∈ parabolic i ν J, average hG f (x⁻¹ * d * τ x) ≠ 0 → d ∈ parabolic i ν R) :
    rationalKernel hG i ν R θ ω f s x x = rationalKernel hG i ν J θ ω f s x x := by
  let g (d : A) := s.indicator (fun t => (ω x : ℂ) * average hG f (x⁻¹ * t * τ x)) d
  have he (L : Set (characterLattice T)) : rationalKernel hG i ν L θ ω f s x x =
      ∑' d : A, (parabolic i ν L : Set A).indicator g d := by
    unfold rationalKernel rationalSum
    rw [one_mul]
    exact tsum_subtype (parabolic i ν L : Set A) g
  rw [he,he]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ parabolic i ν R
  · exact (Set.indicator_of_mem hd g).trans (Set.indicator_of_mem (hle hd) g).symm
  rw [Set.indicator_of_notMem hd]
  symm
  apply Set.indicator_apply_eq_zero.mpr
  intro hd'
  apply Set.indicator_apply_eq_zero.mpr
  intro _
  exact mul_eq_zero_of_right _ (Classical.byContradiction fun h => hd (hs d hd' h))

end Support

variable [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- Relative Siegel partition sum with the rational kernel on each parabolic. -/
def rationalRelativeKernel (Q : Finset (characterLattice T)) (p : V T) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x : A) : ℂ :=
  letI := indices hG hi b.perm
  ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
    (relativeCoefficient hG hi D b Q I (height hi hK hρ x - p) : ℂ) *
    rationalKernel hG i ν (roots b.perm I) θ ω f s x x

include hν in
set_option maxHeartbeats 1000000 in
/-- For fixed truncation parameters and compact test support the nonzero
locus in the truncated Siegel sets has uniformly bounded root coordinates. -/
theorem rationalRelativeKernel_support (hθ : FixesPair i ν θ) (hb : b.Transports)
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ p : V T) (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ω : A →* Circle) (f : A → ℂ), tsupport f ⊆ Ω →
    ∀ (s : Set A) (Q : Finset (characterLattice T)), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p, x ∈ normOneSubgroup F G →
    rationalRelativeKernel hG hi D b hK hρ Q p ω f s x ≠ 0 →
    ∀ α ∈ simpleRelativeRoots i ν, |eval T α (height hi hK hρ x)| ≤ B := by
  let := indices hG hi b.perm
  have : Finite (Orbit b.perm) := Finite.of_injective
    (fun o : Orbit b.perm => ({o} : Set (Orbit b.perm))) Set.singleton_injective
  obtain ⟨r,-,hop⟩ := orbitPairing F G hG T i hi ν hν D θ hθ b hb T₁ p
  obtain ⟨c,-,hs⟩ := siegelSupport F G hG T i hi ν hν θ hθ b hb K hK hρ C hC Ω hΩ r
  obtain ⟨B,hB,hpair⟩ := hop c (c + 1)
  refine ⟨B,hB,?_⟩
  intro ω f hf s Q hQ x hx hn hne
  let H := height hi hK hρ x
  have hx₀ := mem_siegelSet_empty hi hK hρ C hx.1
  obtain ⟨-,-,-,-,a,ha,-,-,-,he⟩ := exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hx.1
  have hpos : ∀ α ∈ Q, 0 < eval T α (H - T₁) := fun α hα => by
    unfold H
    rw [he]
    exact ha α hα
  obtain ⟨hlow, hc⟩ := hpair Q hQ H hpos hx.2
  let w (I : Index b.perm) := relativeCoefficient hG hi D b Q I (H - p)
  let k (I : Index b.perm) := rationalKernel hG i ν (roots b.perm I) θ ω f s x x
  let g (I : Index b.perm) := (-1 : ℂ) ^ exponent b.perm I * (w I : ℂ) * k I
  change ∑ I, g I ≠ 0 at hne
  have hs' (I : Index b.perm) (hw : w I ≠ 0) (d : A) (hd : d ∈ parabolic i ν (roots b.perm I))
      (h : average hG f (x⁻¹ * d * τ x) ≠ 0) :
      (∀ α : simpleRelativeRoots i ν, |eval T α.val H - eval T (b.perm α).val H| ≤ c) ∧
      ∀ R ⊆ roots b.perm I, (∀ α ∈ roots b.perm I \ R, c < eval T α H) → d ∈ parabolic i ν R := by
    obtain ⟨z,hz,hz'⟩ := RadicalDecayProof.exists_mem_tsupport_of_average_ne_zero hG f _ h
    exact hs I x hx₀ hn (hlow I hw) d hd 1 (Subgroup.one_mem _) z hz (by rw [one_mul]; exact hf hz')
  obtain ⟨I,-,hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hw : w I ≠ 0 := fun h => hI (by simp [g,h])
  have hk : k I ≠ 0 := right_ne_zero_of_mul hI
  obtain ⟨d,hd,h⟩ := exists_of_rationalKernel_ne_zero hG ω f s x _ hk
  rcases hc (hs' I hw d hd h).1 ⟨I,hw⟩ with hbd | ⟨o,t,ht,-,hto,-,hinv⟩
  · exact hbd
  exfalso
  apply hne
  rw [sum_eq_sum_filter_insert o g]
  apply Finset.sum_eq_zero
  intro L hL
  have ho := (Finset.mem_filter.mp hL).2
  have hw' : w L = w (insert o L) := hinv L ho
  by_cases hzero : w (insert o L) = 0
  · simp only [g,hw',hzero,Int.cast_zero,mul_zero,zero_mul,add_zero]
  have hsub : roots b.perm L ⊆ roots b.perm (insert o L) := by
    rintro α ⟨ha',ha''⟩
    exact ⟨ha',Set.mem_insert_of_mem _ ha''⟩
  have heq : k L = k (insert o L) := by
    apply rationalKernel_eq_of_support hG ω f s x
      (RadicalDecayProof.parabolic_le_parabolic i ν hG hi hν (roots_subset b.perm L)
        (roots_subset b.perm (insert o L)) hsub)
    intro d hd h
    refine (hs' _ hzero d hd h).2 _ hsub ?_
    intro α hα
    have := hto α (roots_insert_diff_subset b.perm o L hα)
    linarith [le_trans (le_max_right (1 : ℝ) _) ht]
  dsimp only [g]
  rw [← exponent_insert_add_one b.perm ho, pow_succ, hw', heq]
  ring

end Langlands.TraceFormula.GeometricKernel.Adelic
