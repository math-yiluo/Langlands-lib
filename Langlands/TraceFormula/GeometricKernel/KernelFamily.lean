import Langlands.TraceFormula.GeometricKernel.ExpansionProof
import Langlands.TraceFormula.GeometricKernel.DiagonalProof
import Langlands.TraceFormula.GeometricKernel.CutoffBoundsProof
import Langlands.TraceFormula.GeometricKernel.StructureProof

/-! # Siegel partition and quotient descent for a family of parabolic kernels -/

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
local notation "P" => fun I => parabolic i ν (roots b.perm I)
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "X" => RestrictionSplitCentre.CanonicalQuotient F G
local notation "Δ₀" => simpleFinset ν hG hi

/-- Signed geometric diagonal with an arbitrary two-variable kernel at each index. -/
def familyDiagonal (p : V T) (ker : Index b.perm → A → A → ℂ) : A → ℂ :=
  letI := indices hG hi b.perm
  modifiedDiagonal Γ (P) (exponent b.perm)
    (fun I x => (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ)) ker

/-- The signed relative sum for a lower ordinary parabolic, before the Siegel indicator. -/
def familyRelative (Q : Finset (characterLattice T)) (p : V T)
    (ker : Index b.perm → A → A → ℂ) (x : A) : ℂ :=
  letI := indices hG hi b.perm
  ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
    (relativeCoefficient hG hi D b Q I (height hi hK hρ x - p) : ℂ) * ker I x x

include hν in
/-- A continuous family whose diagonal is rationally and centrally invariant
descends to a measurable locally bounded sum on the canonical quotient. -/
theorem familyDiagonal_descent (p : V T) (ker : Index b.perm → A → A → ℂ)
    (hc : ∀ I, Continuous (Function.uncurry (ker I)))
    (hk : ∀ I, ∀ t ∈ P I, ∀ x, ker I (t * x) (t * x) = ker I x x)
    (hz : ∀ I, ∀ z ∈ Z, ∀ x, ker I (z * x) (z * x) = ker I x x) :
    let k := familyDiagonal hG hi D b hK hρ p ker
    let kQ := fun q : X => k q.out
    IsLocallyBoundedInvariant H k ∧ Measurable kQ ∧
    ∀ x : A, kQ (LeftCosetSpace.mk H x) = k x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := indices hG hi b.perm
  let cut := fun (I : Index b.perm) (x : A) =>
    (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ)
  have hcut (I) := cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ p
  have hloc (I) : IsLocallyBoundedInvariant (P I) (cut I) := by
    refine ⟨(hcut I).1, fun _ _ => ⟨1, fun x _ => (hcut I).2.1 x⟩, ?_⟩
    exact fun _ ht y => congrArg (Int.cast : ℤ → ℂ)
      (ExpansionProof.twistedTauHat_mul_left hG hi hν D hK hρ b.perm I ht p y)
  exact (diagonalDescent hG (P) (exponent b.perm) cut ker
    (fun I => parabolic_le_rational i ν _) hloc hc hk
    (fun I z h x => ⟨(hcut I).2.2.1 z h x,hz I z h x⟩) (fun I => (hcut I).2.2.2)).2

include hν in
open ExpansionProof in
set_option maxHeartbeats 1000000 in
/-- Regrouping by the ordinary lower parabolic uses only invariance of each
diagonal under its rational parabolic. The depth is independent of the family. -/
theorem familyExpansion
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (T₁ : V T) (hCK : C.compactSubgroup = K) (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hrel : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ ker : Index b.perm → A → A → ℂ,
    (∀ I, ∀ t ∈ P I, ∀ y, ker I (t * y) (t * y) = ker I y y) →
    let W := fun Q y => (siegelIndicator hG hi D hK hρ C Q T₁ p y : ℂ) *
      familyRelative hG hi D b hK hρ Q p ker y
    (∀ Q ∈ (Δ₀).powerset, ∀ t ∈ parabolic i ν Q, ∀ y, W Q (t * y) = W Q y) ∧
    ∀ x : A,
    let R := fun (Q : Finset (characterLattice T)) (δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ)) =>
      W Q ((δ.out : Γ).val * x)
    (∀ Q ∈ (Δ₀).powerset, (Function.support (R Q)).Finite) ∧
    familyDiagonal hG hi D b hK hρ p ker x = ∑ Q ∈ (Δ₀).powerset, ∑' δ, R Q δ := by
  let L := (Δ₀).powerset
  obtain ⟨c₀, hc₀⟩ := hrel C T₁ hCK hcov
  refine ⟨c₀ + 1, fun p hp ker hker => ?_⟩
  have hpart := hc₀ p fun β hβ => by linarith [hp β hβ]
  let := indices hG hi b.perm
  let Δ := simpleFinset ν hG hi
  -- The ordinary Levi roots of each twisted index, as a subset of `Δ`.
  let SI : Index b.perm → Finset (characterLattice T) := fun I => Δ.filter (· ∈ roots b.perm I)
  have hSI (I : Index b.perm) : (SI I : Set (characterLattice T)) = roots b.perm I := by
    ext a
    simp only [SI, Finset.coe_filter, Set.mem_ofPred_eq, Δ, mem_simpleFinset]
    exact ⟨fun h => h.2, fun h => ⟨roots_subset _ _ h, h⟩⟩
  have hSIΔ (I : Index b.perm) : SI I ⊆ Δ := Finset.filter_subset _ _
  let cut : Index b.perm → A → ℂ := fun I y =>
    (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)
  let g : Index b.perm → Finset (characterLattice T) → A → ℂ := fun I R y =>
    (relativePartitionCoefficient hG hi D hK hρ C T₁ p R (SI I) y : ℂ) * (cut I y * ker I y y)
  -- Finite support of the twisted cutoff on `P(F) \ G(F)`, from the bound on the compact `{x}`.
  have hfinI (I : Index b.perm) (x : A) : (Function.support fun c : LeftCosetSpace
      ((parabolic i ν (roots b.perm I)).subgroupOf Γ) => cut I ((c.out : Γ).val * x)).Finite := by
    obtain ⟨-, -, -, h⟩ := cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ p
    exact (h {x} isCompact_singleton).subset fun c hc => ⟨x, rfl, hc⟩
  have hPD (I : Index b.perm) (x : A) := parabolicDiagonal_eq_relativeSum hG hi hν D hK hρ C T₁ p
    (roots b.perm I) (SI I) (hSI I) (hSIΔ I) (cut I) (ker I) x
    (fun t ht y => congrArg (fun k : ℤ => (k : ℂ))
      (twistedTauHat_mul_left hG hi hν D hK hρ b.perm I ht p y))
    (hker I) (hfinI I x) hpart
  intro W
  -- The relative summand above `Q` is the sum of the regrouped terms of the `P ⊇ Q`.
  have hW (Q : Finset (characterLattice T)) (y : A) :
      W Q y = ∑ I, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q y else 0 := by
    simp only [W, familyRelative, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Q ⊆ SI I
    · have h' : (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
        rw [← hSI I, Finset.coe_subset]; exact h
      simp only [relativeCoefficient, h, h', ↓reduceIte, g, relativePartitionCoefficient, cut,
        hSI I]
      push_cast
      ring
    · have h' : ¬ (Q : Set (characterLattice T)) ⊆ roots b.perm I := by
        rw [← hSI I, Finset.coe_subset]; exact h
      simp only [relativeCoefficient, h, h', ↓reduceIte, Int.cast_zero, mul_zero, zero_mul]
  -- Each regrouped term above `Q` is left `Q(F)`-invariant.
  have hg_inv (I : Index b.perm) (Q : Finset (characterLattice T)) (hQ : Q ⊆ SI I) (t : A)
      (ht : t ∈ parabolic i ν Q) (y : A) : g I Q (t * y) = g I Q y := by
    have ht' := (ExpansionProof.mem_parabolic_iff _ _).mp ht
    have htI : t ∈ parabolic i ν (roots b.perm I) :=
      parabolic_mono hG hi hν (by rw [← hSI I, Finset.coe_subset]; exact hQ)
        (roots_subset _ _) ht
    simp only [g, cut, relativePartitionCoefficient]
    rw [siegelIndicator_mul_left hG hi D hK hρ C T₁ p Q ht',
      tau_height_mul_left parabolicSpacesComparison hG hi hν D hK hρ p _
        (fun a ha => (mem_simpleFinset hG hi).mp (hSIΔ I (hQ ha))) ht',
      twistedTauHat_mul_left hG hi hν D hK hρ b.perm I htI p y, hker I t htI y]
  refine ⟨fun Q _ t ht y => ?_, fun x => ?_⟩
  · rw [hW Q (t * y), hW Q y]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hQ : Q ⊆ SI I
    · simp only [hQ, ↓reduceIte, hg_inv I Q hQ t ht y]
    · simp only [hQ, ↓reduceIte]
  intro R
  have hRfin (Q : Finset (characterLattice T)) (I : Index b.perm) :
      (Function.support fun δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ) =>
        if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
        else 0).Finite := by
    by_cases h : Q ⊆ SI I
    · refine ((hPD I x).1 Q h).subset fun δ hδ hz => hδ ?_
      simp only [h, ↓reduceIte]
      rw [show g I Q ((δ.out : Γ).val * x) = 0 from hz, mul_zero]
    · simp only [h, ↓reduceIte]
      exact Set.finite_empty.subset fun _ hδ => (hδ rfl).elim
  refine ⟨fun Q _ => ?_, ?_⟩
  · have hfun : R Q = fun δ => ∑ I, if Q ⊆ SI I then
        (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x) else 0 :=
      funext fun δ => hW Q _
    rw [hfun]
    exact (Set.Finite.biUnion Finset.univ.finite_toSet fun I _ => hRfin Q I).subset
      (Finset.support_sum _ _)
  calc familyDiagonal hG hi D b hK hρ p ker x
      = ∑ I, (-1 : ℂ) ^ exponent b.perm I *
          parabolicDiagonal Γ (parabolic i ν (roots b.perm I)) (cut I) (ker I) x := rfl
    _ = ∑ I, ∑ Q ∈ L, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I *
          ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), g I Q ((δ.out : Γ).val * x)
        else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [(hPD I x).2, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun Q hQ => ?_).trans
        (Finset.sum_subset (Finset.powerset_mono.mpr (hSIΔ I)) fun Q _ hQ => ?_)
      · exact (ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_powerset.mp hQ))).symm
      · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hQ (Finset.mem_powerset.mpr h))
    _ = ∑ Q ∈ L, ∑ I, if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I *
          ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), g I Q ((δ.out : Γ).val * x)
        else 0 := Finset.sum_comm
    _ = ∑ Q ∈ L, ∑' δ, R Q δ := by
      refine Finset.sum_congr rfl fun Q _ => ?_
      symm
      calc ∑' δ, R Q δ
          = ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ), ∑ I,
              (if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
              else 0) := tsum_congr fun δ => hW Q _
        _ = ∑ I, ∑' δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ),
              (if Q ⊆ SI I then (-1 : ℂ) ^ exponent b.perm I * g I Q ((δ.out : Γ).val * x)
              else 0) :=
            Summable.tsum_finsetSum fun I _ => summable_of_hasFiniteSupport (hRfin Q I)
        _ = _ := Finset.sum_congr rfl fun I _ => by
          by_cases h : Q ⊆ SI I
          · simp only [h, ↓reduceIte, tsum_mul_left]
          · simp only [h, ↓reduceIte, tsum_zero]

end Langlands.TraceFormula.GeometricKernel.Adelic
