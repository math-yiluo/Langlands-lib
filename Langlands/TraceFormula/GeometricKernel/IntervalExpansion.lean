import Langlands.TraceFormula.GeometricKernel.NestedPartition

/-! # Expansion of the relative diagonal over ordinary lower parabolics -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical


namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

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

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ : V T)

/-- Ordinary truncated Siegel indicator times the mixed sum up to `U`. -/
def intervalSummand (Q : Finset (characterLattice T)) (U : Index b.perm) (p : V T)
    (ω : A →* Circle) (f : A → ℂ) (s : Set A) (x : A) : ℂ :=
  (siegelIndicator hG hi D hK hρ C Q T₁ p x : ℂ) *
    intervalKernel hG hi hν D b hK hρ Q U p ω f s x

local notation "W₀" => intervalSummand hG hi hν D b hK hρ C T₁

theorem intervalSummand_eq_zero {Q : Finset (characterLattice T)} {U : Index b.perm}
    (h : ¬ (Q : Set (characterLattice T)) ⊆ R U) (p : V T) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x : A) : W₀ Q U p ω f s x = 0 := by
  unfold intervalSummand intervalKernel
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  have hz : intervalCoefficient hG hi hν D b Q I U (ht x - p) = 0 := by
    by_contra hc
    obtain ⟨hQ,hI,-⟩ := intervalCoefficient_active hG hi hν D b hc
    apply h
    intro a ha
    obtain ⟨ha',ho⟩ := hQ ha
    exact ⟨ha',hI ho⟩
  rw [hz, Int.cast_zero, zero_mul, mul_zero]

set_option maxHeartbeats 1500000 in
/-- For sufficiently positive parameters the relative diagonal is a sum over
ordinary lower parabolics on the rational quotient of the upper parabolic. -/
theorem intervalExpansion (hCK : C.compactSubgroup = K) (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hrel : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
    (∀ I : Index b.perm, let J := R I
      ∀ t ∈ parabolic i ν J, ∀ y, kernel i ν hG J θ ω f s (t * y) (t * y) =
        kernel i ν hG J θ ω f s y y) →
    ∀ U : Index b.perm,
    (∀ Q ∈ (Δ).powerset, ∀ a : Γ, a ∈ P₁ Q → ∀ y,
      W₀ Q U p ω f s (a.val * y) = W₀ Q U p ω f s y) ∧
    ∀ x : A,
    let v := fun (Q : Finset (characterLattice T)) (δ : NestedCosets (P₁ Q) (P₀ U)) =>
      W₀ Q U p ω f s (δ.out.val.val * x)
    (∀ Q ∈ (Δ).powerset, (Function.support (v Q)).Finite) ∧
    D₀ U p ω f s x = ∑ Q ∈ (Δ).powerset, ∑' δ, v Q δ := by
  obtain ⟨c₀,hc₀⟩ := hrel C T₁ hCK hcov
  refine ⟨c₀ + 1, fun p hp ω f s hk U => ?_⟩
  have hpart := hc₀ p fun β hβ => by linarith [hp β hβ]
  let := indices hG hi b.perm
  let SI (I : Index b.perm) := (Δ).filter (· ∈ R I)
  have hSI (I : Index b.perm) : (SI I : Set (characterLattice T)) = R I := by
    ext a
    simp only [SI, Finset.coe_filter, Set.mem_ofPred_eq, mem_simpleFinset]
    exact ⟨fun h => h.2, fun h => ⟨roots_subset _ _ h, h⟩⟩
  have hSIΔ (I : Index b.perm) : SI I ⊆ Δ := Finset.filter_subset _ _
  let w (I : Index b.perm) (Q : Finset (characterLattice T)) (y : A) :=
    (relativePartitionCoefficient hG hi D hK hρ C T₁ p Q (SI I) y : ℂ)
  let g (I : Index b.perm) := g₀ I U p ω f s
  let a₀ (I : Index b.perm) (Q : Finset (characterLattice T)) (y : A) :=
    if Q ⊆ SI I then w I Q y * g I y else 0
  have hW (Q : Finset (characterLattice T)) (y : A) : W₀ Q U p ω f s y = ∑ I, a₀ I Q y := by
    simp only [intervalSummand, intervalKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have he : (Q : Set (characterLattice T)) ⊆ R I ↔ Q ⊆ SI I := by
      rw [← hSI I, Finset.coe_subset]
    simp only [intervalCoefficient, he, a₀, w, relativePartitionCoefficient, g, relativePiece,
      hSI I, Int.cast_mul]
    split <;> simp only [Int.cast_zero, Int.cast_mul] <;> ring
  have hle (I : Index b.perm) (Q : Finset (characterLattice T)) (hQ : Q ⊆ SI I) : P₁ Q ≤ P₀ I :=
    parabolicRationalSubgroup_mono hG hi hν (by rw [← hSI I, Finset.coe_subset]; exact hQ)
      (roots_subset _ _)
  have hw (I : Index b.perm) (Q : Finset (characterLattice T)) (hQ : Q ⊆ SI I) (t : Γ)
      (ht' : t ∈ P₁ Q) (y : A) : w I Q (t.val * y) = w I Q y := by
    have htQ := (mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage _).mp ht'
    simp only [w, relativePartitionCoefficient]
    rw [siegelIndicator_mul_left hG hi D hK hρ C T₁ p Q htQ,
      tau_height_mul_left parabolicSpacesComparison hG hi hν D hK hρ p _
        (fun _ ha => (mem_simpleFinset hG hi).mp (hSIΔ I (hQ ha))) htQ]
  have hg (I : Index b.perm) (t : Γ) (ht' : t ∈ P₀ I) (y : A) : g I (t.val * y) = g I y :=
    relativePiece_mul hG hi hν D b hK hρ hk I U p ht' y
  refine ⟨fun Q _ t ht' y => ?_, fun x => ?_⟩
  · rw [hW, hW]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hQ : Q ⊆ SI I
    · simp only [a₀, hQ, ↓reduceIte, hw I Q hQ t ht', hg I t (hle I Q hQ ht')]
    · simp only [a₀, hQ, ↓reduceIte]
  intro v
  let a (I : Index b.perm) (Q : Finset (characterLattice T)) (δ : NestedCosets (P₁ Q) (P₀ U)) :=
    a₀ I Q (δ.out.val.val * x)
  have hx (I : Index b.perm) :
      (∀ Q ∈ (Δ).powerset, (Function.support (a I Q)).Finite) ∧
      (∑' c : NestedCosets (P₀ I) (P₀ U), g I (c.out.val.val * x)) =
        ∑ Q ∈ (Δ).powerset, ∑' δ, a I Q δ := by
    by_cases hIU : I ⊆ U
    · have hIU' : P₀ I ≤ P₀ U := by
        apply parabolicRationalSubgroup_mono hG hi hν _ (roots_subset b.perm U)
        rintro _ ⟨hα,ho⟩
        exact ⟨hα,hIU ho⟩
      let w' (Q : Finset (characterLattice T)) (z : Γ) := w I Q (z.val * x)
      let g' (z : Γ) := g I (z.val * x)
      have hp' (c : NestedCosets (P₀ I) (P₀ U)) :
          (∀ Q ∈ (SI I).powerset, (Function.support fun d : NestedCosets (P₁ Q) (P₀ I) =>
            w' Q (d.out.val * c.out.val)).Finite) ∧
          ∑ Q ∈ (SI I).powerset, ∑' d : NestedCosets (P₁ Q) (P₀ I),
            w' Q (d.out.val * c.out.val) = 1 := by
        have aux (S : Finset (characterLattice T)) (hS : S ⊆ Δ) (c : Γ) :
            (∀ Q ∈ S.powerset, (Function.support fun d : NestedCosets (P₁ Q) (P₁ S) =>
              (relativePartitionCoefficient hG hi D hK hρ C T₁ p Q S
                (d.out.val.val * (c.val * x)) : ℂ)).Finite) ∧
            ∑ Q ∈ S.powerset, ∑' d : NestedCosets (P₁ Q) (P₁ S),
              (relativePartitionCoefficient hG hi D hK hρ C T₁ p Q S
                (d.out.val.val * (c.val * x)) : ℂ) = 1 := by
          obtain ⟨hf,he⟩ := hpart S (Finset.mem_powerset.mpr hS) (c.val * x)
          refine ⟨fun Q hQ => (hf Q hQ).subset (fun d hd hz => hd ?_), ?_⟩
          · exact congrArg (Int.cast : ℤ → ℂ) hz |>.trans Int.cast_zero
          have hcast := congrArg (fun n : ℤ => (n : ℂ)) he
          rw [Int.cast_sum, Int.cast_one] at hcast
          exact (Finset.sum_congr rfl fun Q hQ =>
            ExpansionProof.cast_tsum_int_of_finite_support (hf Q hQ)).trans hcast
        have hpI : P₁ (SI I) = P₀ I :=
          congrArg (fun J => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)) (hSI I)
        have he := aux (SI I) (hSIΔ I) c.out.val
        rw [hpI] at he
        simpa only [w', w, Subgroup.coe_mul, mul_assoc] using he
      obtain ⟨hf,he⟩ := tsum_nested_partition (P₁) (P₀ I) (P₀ U) (SI I).powerset
        (fun Q hQ => hle I Q (Finset.mem_powerset.mp hQ)) hIU' w' g'
        (fun Q hQ t ht' z => by
          simp only [w', Subgroup.coe_mul, mul_assoc, hw I Q (Finset.mem_powerset.mp hQ) t ht'])
        (fun t ht' z => by simp only [g', Subgroup.coe_mul, mul_assoc, hg I t ht'])
        (finite_relativePiece hG hi hν D b hK hρ I U p ω f s x) hp'
      constructor
      · intro Q _
        by_cases hQ : Q ⊆ SI I
        · simpa only [a, a₀, hQ, ↓reduceIte, w', g'] using hf Q (Finset.mem_powerset.mpr hQ)
        · simp [a, a₀, hQ]
      · refine he.trans ((Finset.sum_congr rfl fun Q hQ => ?_).trans
          (Finset.sum_subset (Finset.powerset_mono.mpr (hSIΔ I)) fun Q _ hQ => ?_))
        · simp only [a, a₀, Finset.mem_powerset.mp hQ, ↓reduceIte, w', g']
        · simp [a, a₀, mt Finset.mem_powerset.mpr hQ]
    · have hz (y : V T) : B₀ y I U = 0 := by
        let := OrbitCones.orbitFintype hG hi b
        exact ConeMatrices.transition_of_not_subset _ _ hIU
      simp [a, a₀, g, relativePiece, hz]
  have hv (Q : Finset (characterLattice T)) : v Q = fun δ => ∑ I, a I Q δ :=
    funext fun δ => hW Q _
  constructor
  · intro Q hQ
    rw [hv]
    exact (Set.Finite.biUnion Finset.univ.finite_toSet fun I _ => (hx I).1 Q hQ).subset
      (Finset.support_sum _ _)
  · unfold relativeDiagonal
    refine (Finset.sum_congr rfl fun I _ => (hx I).2).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [hv]
    exact (Summable.tsum_finsetSum fun I _ => summable_of_hasFiniteSupport ((hx I).1 Q hQ)).symm

end Langlands.TraceFormula.GeometricKernel.Adelic
