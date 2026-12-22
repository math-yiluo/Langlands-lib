import Langlands.TraceFormula.GeometricKernel.ShiftedIntegral
import Langlands.TraceFormula.TwistedParabolic.ConeSupport

/-! # Intermediate parabolic terms in the shifted geometric diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

/-- Expand a cutoff in finitely many terms with finite coset support. -/
theorem parabolicDiagonal_sum {A B : Type*} [Group A] [Fintype B] (Γ P : Subgroup A)
    (cut : A → ℂ) (K : A → A → ℂ) (x : A) (a : ℂ) (u : B → A → ℂ)
    (hu : ∀ g, a * cut g = ∑ j, u j g)
    (hf : ∀ j, {c : LeftCosetSpace (P.subgroupOf Γ) | u j ((c.out : Γ).val * x) ≠ 0}.Finite) :
    a * parabolicDiagonal Γ P cut K x = ∑ j, parabolicDiagonal Γ P (u j) K x := by
  let v (j : B) (c : LeftCosetSpace (P.subgroupOf Γ)) :=
    let g := (c.out : Γ).val * x
    u j g * K g g
  have hs : ∀ j ∈ Finset.univ, Summable (v j) := by
    intro j _
    apply summable_of_hasFiniteSupport
    exact (hf j).subset fun _ hc => left_ne_zero_of_mul hc
  change _ = ∑ j, ∑' c, v j c
  rw [parabolicDiagonal, ← tsum_mul_left, ← Summable.tsum_finsetSum hs]
  refine tsum_congr fun c => ?_
  dsimp only [v]
  rw [← mul_assoc, hu, Finset.sum_mul]

namespace Adelic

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
local notation "Γ" => rationalSubgroup F G
local notation "R" => roots b.perm
local notation "ht" => height hi hK hρ
local notation "c₀" => OrbitCones.translatedTerm hG hi hν D b hK hρ
local notation "τ₀" => tauHat hG hi D b.perm

/-- Group the terms in the translated diagonal by the intermediate index `J`. -/
def intermediateDiagonal (J : Index b.perm) (t : V T) (ω : A →* Circle) (f : A → ℂ)
    (s : Set A) (z x : A) : ℂ :=
  let := indices hG hi b.perm
  ∑ I, parabolicDiagonal Γ (parabolic i ν (R I)) (fun g => (c₀ I J t g z : ℂ))
    (kernel i ν hG (R I) θ ω f s) x

local notation "U₀" => intermediateDiagonal hG hi hν D b hK hρ

omit [LocallyOfFiniteType G.X.hom] in
theorem translatedTerm_sum (I : Index b.perm) (t : V T) (g z : A) :
    let := indices hG hi b.perm
    (-1 : ℂ) ^ exponent b.perm I * (τ₀ I (ht (g * z) - t) : ℂ) =
      ∑ J, (c₀ I J t g z : ℂ) := by
  have h := OrbitCones.tauHat_sub hG hi hν D b (ht g - t) (ht g - ht (g * z)) I
  rw [show ht g - t - (ht g - ht (g * z)) = ht (g * z) - t by abel] at h
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    OrbitCones.translatedTerm] using congrArg (Int.cast : ℤ → ℂ) h

theorem shiftedDiagonal_eq_sum (hcut : CutoffBoundsStatement)
    (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z x : A) :
    let := indices hG hi b.perm
    shiftedDiagonal hG hi D b hK hρ t ω f s z x = ∑ J, U₀ J t ω f s z x := by
  let := indices hG hi b.perm
  dsimp only [shiftedDiagonal, modifiedDiagonal, intermediateDiagonal]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  refine parabolicDiagonal_sum Γ _ _ _ _ _ (fun J g => (c₀ I J t g z : ℂ))
    (fun g => translatedTerm_sum hG hi hν D b hK hρ I t g z) ?_
  intro J
  apply (OrbitCones.finite_translatedTerm hG hi hν D b hK hρ hcut I J t
    (Ω := {x}) (U := {z}) isCompact_singleton isCompact_singleton).subset
  intro c hc
  exact ⟨x, rfl, z, rfl, fun he => hc ((congrArg (Int.cast : ℤ → ℂ) he).trans Int.cast_zero)⟩

theorem intermediateDiagonal_top (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (z x : A) : U₀ Set.univ t ω f s z x = diagonal hG hi D b hK hρ t ω f s x := by
  unfold intermediateDiagonal diagonal modifiedDiagonal
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [parabolicDiagonal, parabolicDiagonal, ← tsum_mul_left]
  refine tsum_congr fun c => ?_
  simp only [OrbitCones.translatedTerm, OrbitCones.gamma_diag, mul_one, OrbitCones.dual_top,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]

/-- The contribution from proper intermediate parabolics on the ambient group. -/
def properDiagonal (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z x : A) : ℂ :=
  let := indices hG hi b.perm
  ∑ J ∈ Finset.univ.erase Set.univ, U₀ J t ω f s z x

theorem shiftedDiagonal_sub_eq_proper (hcut : CutoffBoundsStatement)
    (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z x : A) :
    shiftedDiagonal hG hi D b hK hρ t ω f s z x - diagonal hG hi D b hK hρ t ω f s x =
      properDiagonal hG hi hν D b hK hρ t ω f s z x := by
  let := indices hG hi b.perm
  rw [shiftedDiagonal_eq_sum hG hi hν D b hK hρ hcut, sub_eq_iff_eq_add,
    ← intermediateDiagonal_top hG hi hν D b hK hρ t ω f s z x, properDiagonal]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ Set.univ)).symm

theorem diagonal_conjugate_eq_sum [IsAffine G.X.left] (hcut : CutoffBoundsStatement)
    (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z x : A) :
    let := indices hG hi b.perm
    diagonal hG hi D b hK hρ t ω (conjugateTest (adelicPointsIso F θ).toMulEquiv z f) s (x * z) =
      (ω z : ℂ) * ∑ J, U₀ J t ω f s z x := by
  rw [diagonal_conjugate, shiftedDiagonal_eq_sum hG hi hν D b hK hρ hcut]

end Adelic

end Langlands.TraceFormula.GeometricKernel
