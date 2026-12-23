import Langlands.TraceFormula.GeometricKernel.IntervalExpansion
import Langlands.TraceFormula.GeometricKernel.BoundednessProof

/-! # Absolute periodization of the relative diagonal in a fixed height band -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical


namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic
open RepresentationGrowth Automorphic.GroupSchemeFunctions
open scoped ENNReal

theorem nested_enorm_sum {X : Type*} [Group X] {L M : Subgroup X} (hle : L ≤ M)
    (f : X → ℂ) (hf : ∀ a ∈ L, ∀ z, f (a * z) = f z) :
    (∑' c : LeftCosetSpace M, ∑' d : NestedCosets L M, ‖f (d.out.val * c.out)‖ₑ) =
      ∑' e : LeftCosetSpace L, ‖f e.out‖ₑ := by
  let e := rightCosetTower hle
  refine Eq.trans ?_ (e.tsum_eq (fun r : LeftCosetSpace L => ‖f r.out‖ₑ))
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun c => tsum_congr fun d => ?_
  let a := d.out.val * c.out
  have he : (e (c,d)).out * a⁻¹ ∈ L :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq (e (c,d))).symm)
  have h := hf _ he a
  rw [inv_mul_cancel_right] at h
  exact congrArg (fun w : ℂ => ‖w‖ₑ) h.symm

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "ht" => height hi hK hρ
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
local notation "B₀" => OrbitCones.dual hG hi hν D b

local notation "P₁" => fun Q : Finset (characterLattice T) =>
  parabolicRationalSubgroup F (Standard.parabolicHom i ν (Q : Set (characterLattice T)))
local notation "g₀" => relativePiece hG hi hν D b hK hρ
local notation "Δ" => simpleFinset ν hG hi
local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ

local notation "band" => fixedBand hG hi hν D b

/-- The relative diagonal restricted to a band in the upper fixed height. -/
def bandDiagonal (U : Index b.perm) (p : V T) (L : ℝ) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x : A) : ℂ :=
  if ht x - p ∈ band U L then D₀ U p ω f s x else 0

local notation "v₀" => bandDiagonal hG hi hν D b hK hρ

variable [IsAffine G.X.left]
  (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ : V T)

set_option maxHeartbeats 1800000 in
/-- The absolute sum over the rational cosets of the upper parabolic is bounded
uniformly on the norm-one group. -/
theorem bandBound (hθ : FixesPair i ν θ) (hb : b.Transports) (hCK : C.compactSubgroup = K)
    (hcov : IsSiegelCovering hG hi hK hρ C T₁) (hrel : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A), IsAdelicTestFunction F G f →
    (∀ I : Index b.perm, let J := R I
      ∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) →
    (∀ I : Index b.perm, let J := R I
      ∀ t ∈ parabolic i ν J, ∀ y, kernel i ν hG J θ ω f s (t * y) (t * y) =
        kernel i ν hG J θ ω f s y y) →
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∀ (U : Index b.perm) (x : A), x ∈ normOneSubgroup F G →
      ∑' r : Cosets b.perm U, ‖v₀ U p L ω f s (r.out.val * x)‖ₑ ≤ B := by
  obtain ⟨c,hc⟩ := intervalExpansion hG hi hν D b hK hρ C T₁ hCK hcov hrel
  refine ⟨c,fun p hp ω f s hf hs hk L hL => ?_⟩
  obtain ⟨_,σ,hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  let hsm := hG.smoothDimension_spec
  obtain ⟨N,ρ,hN,hclosed,-⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup σ hσ hsm
    (adelicDifferentialCommutator_of_smooth F G hsm)
  obtain ⟨m,M,hM,hsum⟩ := cosetBound_enorm F G ρ hN hclosed
  obtain ⟨B,hB,hdec⟩ := intervalDecay hG hi hν D θ hθ b hb K hK hρ C hCK N ρ hN hclosed
    f hf T₁ p m L hL
  let Qs := (Δ).powerset
  refine ⟨∑ _Q ∈ Qs, ENNReal.ofReal (M * B), ENNReal.sum_ne_top.mpr (fun _ _ =>
    ENNReal.ofReal_ne_top), fun U x hx => ?_⟩
  obtain ⟨hinv,hexp⟩ := hc p hp ω f s hk U
  let w Q := intervalSummand hG hi hν D b hK hρ C T₁ Q U p ω f s
  let W (Q : Finset (characterLattice T)) (y : A) :=
    if ht y - p ∈ band U L then w Q y else 0
  have hW (Q : Finset (characterLattice T)) (hQ : Q ∈ Qs) (a : Γ) (ha : a ∈ P₁ Q) (y : A) :
      W Q (a.val * y) = W Q y := by
    by_cases h : (Q : Set (characterLattice T)) ⊆ R U
    · have h' : a ∈ P₀ U := parabolicRationalSubgroup_mono hG hi hν h (roots_subset _ _) ha
      simp only [W, w, fixedBand_mul hG hi hν D b hK hρ U h', hinv Q hQ a ha]
    · simp only [W, w, intervalSummand_eq_zero hG hi hν D b hK hρ C T₁ h, ite_self]
  have hdiag (y : A) : v₀ U p L ω f s y =
      ∑ Q ∈ Qs, ∑' d : NestedCosets (P₁ Q) (P₀ U), W Q (d.out.val.val * y) := by
    have he (Q : Finset (characterLattice T)) (d : NestedCosets (P₁ Q) (P₀ U)) :
        W Q (d.out.val.val * y) = if ht y - p ∈ band U L then w Q (d.out.val.val * y) else 0 := by
      simp only [W, fixedBand_mul hG hi hν D b hK hρ U d.out.property]
    by_cases hy : ht y - p ∈ band U L
    · simp only [bandDiagonal, hy, ↓reduceIte, he]
      exact (hexp y).2
    · simp only [bandDiagonal, hy, ↓reduceIte, he, tsum_zero, Finset.sum_const_zero]
  have hbound (Q : Finset (characterLattice T)) (hQ : Q ∈ Qs) :
      ∑' r : Cosets b.perm U, ∑' d : NestedCosets (P₁ Q) (P₀ U),
        ‖W Q (d.out.val.val * (r.out.val * x))‖ₑ ≤ ENNReal.ofReal (M * B) := by
    by_cases h : (Q : Set (characterLattice T)) ⊆ R U
    · have hle : P₁ Q ≤ P₀ U := parabolicRationalSubgroup_mono hG hi hν h (roots_subset _ _)
      let u (a : Γ) := W Q (a.val * x)
      have hu (a : Γ) (ha : a ∈ P₁ Q) (z : Γ) : u (a * z) = u z := by
        simp only [u, Subgroup.coe_mul, mul_assoc, hW Q hQ a ha]
      refine le_trans (le_of_eq ?_) (hsum (P₁ Q) x (fun δ => u δ.out) B hB ?_)
      · simpa only [u, Subgroup.coe_mul, mul_assoc] using nested_enorm_sum hle u hu
      intro δ hδ
      have hmem : ∃ t ∈ parabolicRationalImage (Standard.parabolicHom i ν (Q : Set (characterLattice T))),
          t * (δ.out.val * x) ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p := by
        by_contra hn
        apply hδ
        simp only [u, W, w, intervalSummand, siegelIndicator, ite_eq_right hn,
          Int.cast_zero, zero_mul, ite_self]
      obtain ⟨_,⟨t,ht',rfl⟩,hmem⟩ := hmem
      let a := t * δ.out
      have he : u a = u δ.out := hu t ht' _
      have hax : a.val * x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p := by
        simp only [a, Subgroup.coe_mul, mul_assoc]
        exact hmem
      have ha : ht (a.val * x) - p ∈ band U L := by
        by_contra hn
        exact hδ (he.symm.trans (ite_eq_right hn))
      have hone : siegelIndicator hG hi D hK hρ C Q T₁ p (a.val * x) = 1 :=
        ite_eq_left ⟨1,Subgroup.one_mem _,by rwa [one_mul]⟩
      refine ⟨a,(LeftCosetSpace.mk_subgroup_mul (P₁ Q) ⟨t,ht'⟩ δ.out).trans (Quotient.out_eq δ),?_⟩
      rw [← he]
      simp only [u, W, ha, ↓reduceIte, w, intervalSummand, hone, Int.cast_one, one_mul]
      exact hdec ω s hs Q (h.trans (roots_subset _ _)) U _ hax
        (Subgroup.mul_mem _ (rationalSubgroup_le_normOneSubgroup F G a.property) hx) ha
    · simp [W,w,intervalSummand_eq_zero hG hi hν D b hK hρ C T₁ h]
  calc
    _ ≤ ∑' r : Cosets b.perm U, ∑ Q ∈ Qs, ∑' d : NestedCosets (P₁ Q) (P₀ U),
          ‖W Q (d.out.val.val * (r.out.val * x))‖ₑ := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [hdiag]
      exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => enorm_tsum_le_tsum_enorm)
    _ = ∑ Q ∈ Qs, ∑' r : Cosets b.perm U, ∑' d : NestedCosets (P₁ Q) (P₀ U),
          ‖W Q (d.out.val.val * (r.out.val * x))‖ₑ :=
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := Finset.sum_le_sum hbound

end Langlands.TraceFormula.GeometricKernel.Adelic
