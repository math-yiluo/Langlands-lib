import Langlands.TraceFormula.Ordinary.ProfileWitness
import Langlands.Stabilization.Global.HeckeRadius

/-! # Counting the infinitesimal characters detected by a compact profile -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace
open TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}

local notation "Ad" => AdelicGroupPoints F G
local notation "InfAd" => InfiniteAdelicGroupPoints F G
local notation "inc" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)

section Spectrum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  {X : Fin n → smoothModel F d} {U : Subgroup (AdelicGroupPoints F G)}
  (P : FixedSpectrum hs X ρ (discretePart ρ) U)

/-- Characters of irreducible copies meeting the level spectrum in a unit
vector of absolute eigenvalue at most `L`. -/
def eigenrowCharacters (L : ℝ) : Set (CanonicalInfinitesimalCharacter F G hs) :=
  {ν | ∃ V ∈ infinitesimalCopies ν ρ hρ, ∃ y ∈ V, ‖y‖ = 1 ∧
    ∃ s, y ∈ P.block s ∧ ‖s‖ ≤ L}

omit [LocallyOfFiniteType G.X.hom] in
theorem eigenrowCharacters_finite {L : ℝ} (hL : 1 ≤ L) :
    (eigenrowCharacters hρ P L).Finite := by
  classical
  let S := eigenrowCharacters hρ P L
  have hx (i : S) : ∃ V ∈ infinitesimalCopies i.val ρ hρ, ∃ y ∈ V, ‖y‖ = 1 ∧
      ∃ s, y ∈ P.block s ∧ ‖s‖ ≤ L := i.property
  choose V hV y hy hn s hs' using hx
  have he : Orthonormal ℂ y := by
    refine ⟨hn, fun {i j} hij => ?_⟩
    exact (infinitesimalCopies_orthogonal (hV i) (hV j)
      (Subtype.val_injective.ne hij)).inner_eq (hy i) (hy j)
  by_contra hinf
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  obtain ⟨m, hm⟩ := exists_nat_gt (P.C * 2 ^ P.b * L ^ P.b)
  obtain ⟨t, ht⟩ := Finset.exists_card_eq (α := S) m
  exact hm.not_ge (ht ▸ P.count_orthonormal y he s L hL t (fun i _ => hs' i))

local notation "π∞" => archimedeanAction ρ hρ inc

omit [CompleteSpace E] in
private theorem eigenrow_of_unit {s : ℂ} {y : E} (hy : y ∈ smoothDomain hs π∞)
    (hn : ‖y‖ = 1) (he : ellipticVector hs X π∞ y = s • y) :
    SmoothEigenrow hs X ρ y s ∧ star s = s ∧ 1 ≤ s.re := by
  have hh : SmoothEigenrow hs X ρ y (star s) := by
    have hr := ellipticValue_row X hρ (LinearIsometry.id) (π := π∞) (fun _ _ => rfl) hy
    refine ⟨fun v => (hr v).1, fun v => ?_⟩
    have hrv : ellipticValue hs X (twistedOrbit ρ 1 y v) =
        ⟪ellipticVector hs X π∞ y, v⟫_ℂ := (hr v).2
    rw [hrv, he, inner_smul_left]
    rfl
  have hne : y ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have hstar : star s = s := (hh.real hρ hne).symm.trans (star_star s)
  rw [hstar] at hh
  exact ⟨hh, hstar, hh.one_le_re hs X hρ hn⟩

omit [LocallyOfFiniteType G.X.hom] [CompleteSpace E] in
private theorem signedAction_of_copy {K : Subgroup (InfiniteAdelicGroupPoints F G)}
    {J : Finset (Fin n)} (hX : AdaptedFrame hs K X J)
    {ν : CanonicalInfinitesimalCharacter F G hs} {V : Submodule ℂ E}
    (hV : V ∈ infinitesimalCopies ν ρ hρ) : SignedAction hs X J π∞ V (hX.signedValue ν) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) InfAd :=
    LieGroup.of_le (n := ∞) (by simp)
  exact hV.2.2.1 ⟨signedSquares hs X J, hX.2.2⟩

end Spectrum

namespace TraceTerm

variable (hG : IsConnectedReductive G) (T : TraceTerm.{0,0} (normOneSubgroup F G))
  (D : TestCompacts F G) (b : D.ordinary.Bound) (C : ArchCartanFrame F G hs) (t : ℝ)
  (ρ : Representation ℂ (AdelicGroupPoints F G) T.E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hp : ∀ g x, T.ρ (canonicalNormOneProjection hG g) x = ρ g x)
  (R : CountedDiscreteSpectrum hs ρ) {Y : Fin R.n → smoothModel F d} {J : Finset (Fin R.n)}

local notation "π∞" => archimedeanAction ρ hρ inc
local notation "pr" => canonicalNormOneProjection hG

include hρ hp in
theorem profileCharacters_finite (hY : AdaptedFrame hs D.K Y J)
    (hR : R.X = normOneTangent hs hG ∘ Y)
    (ha : ∃ A : ℝ, ∀ ν ∈ T.profileCharacters hG D b C t, -A ≤ (hY.signedValue ν).re) :
    (T.profileCharacters hG D b C t).Finite := by
  have hU : IsCompact (b.level : Set (FiniteAdelicGroupPoints F G)) :=
    D.compact_finite.of_isClosed_subset b.level.isClosed b.le
  have hc (x : T.E) : Continuous fun g : InfAd => π∞ g x := by
    have hpr : Continuous pr := (intrinsicNormOneDecomposition F G hG).symm.continuous.snd
    convert (T.continuous x).comp (hpr.comp (ofInfinite F G).continuous) using 1
    exact funext fun g => (hp _ _).symm
  have heq : (boundedAction ρ hρ).comp (normOneEnd hG) = boundedAction ρ hρ := by
    apply MonoidHom.ext
    intro g
    apply ContinuousLinearMap.ext
    intro x
    change ρ (pr g).val x = ρ g x
    rw [← hp, canonicalNormOneProjection_coe, hp]
  obtain ⟨A, hA⟩ := ha
  let B : Submodule ℂ (D.K → ℂ) := b.coeff
  let _ : FiniteDimensional ℂ B := b.finite
  obtain ⟨L, hL, hbound⟩ := hY.exists_ellipticBound.{0} B A
  refine (eigenrowCharacters_finite hρ (R.level b.level hU) hL).subset ?_
  intro ν hν
  obtain ⟨V, hV, w, hw, hn, hw'⟩ := T.exists_profileWitness hG D b ρ hρ hp hν
  obtain ⟨hfix, hcoeff⟩ := (mem_profileAtLevel ρ hρ D.K b.level b.coeff w).mp hw'
  let Z := fixedIn ρ V (NormalizedDiscrete.finiteLevel b.level : Set Ad)
  have hirr : IsIrreducibleSubrepresentation ρ V := hV.1
  have hz : IsClosed (Z : Set T.E) := isClosed_fixedIn ρ (inner_map_map_of_norm hρ) hirr.1 _
  have : CompleteSpace Z := hz.completeSpace_coe
  have hwz : w ∈ Z := by
    refine ⟨hw, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hfix k hk
  have hi (g : InfAd) (x : T.E) (hx : x ∈ Z) : π∞ g x ∈ Z := by
    refine ⟨hirr.2.2.1 _ x hx.1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    change ρ (ofFinite F G k) (ρ (ofInfinite F G g) x) = ρ (ofInfinite F G g) x
    rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F G g k).eq,
      map_mul, Module.End.mul_apply]
    exact congrArg (ρ (ofInfinite F G g)) (hx.2 _ ⟨k, hk, rfl⟩)
  let a := hY.signedValue ν
  have hact : SignedAction hs Y J π∞ Z a := fun u hu => signedAction_of_copy hρ hY hV u hu.1
  obtain ⟨s, y, hy, hsm, he, hny, hpair⟩ := hY.exists_detectingEigenvector hρ hG
    D.compact hc Z hi hact w hwz hn
  have hq := compactSquares_eq_of_signed (J := J) π∞ y hsm a s he (hact ⟨y, hsm⟩ hy)
  have hcoef : (fun k : D.K => ⟪π∞ (k.val)⁻¹ y, w⟫_ℂ) ∈ B := by
    convert hcoeff (innerSL ℂ y) using 1
    funext k
    change ⟪ρ (ofInfinite F G (k.val)⁻¹) y, w⟫_ℂ = ⟪y, ρ (ofInfinite F G k.val) w⟫_ℂ
    rw [← inner_map_map_of_norm hρ (ofInfinite F G k.val) (ρ _ _),
      ← Module.End.mul_apply, ← map_mul, map_inv, mul_inv_cancel, map_one, Module.End.one_apply]
  have hproj : ellipticVector hs R.X π∞ y = s • y := by
    rw [hR]
    have hh := ellipticVector_normOne hs hG Y (boundedAction ρ hρ) y hsm
    rw [heq] at hh
    exact hh.trans he
  obtain ⟨hrow, hre, hpos⟩ := eigenrow_of_unit hρ hsm hny hproj
  have hsub := (le_isotypicPart hρ hirr).trans (isotypicPart_le_discretePart hρ _)
  exact ⟨V, hV, y, hy.1, hny, s, ((R.level b.level hU).mem s y).mpr ⟨⟨hsub hy.1, hy.2⟩, hrow⟩,
    hbound π∞ w y a s hsm hcoef hpair hq (hA ν hν) hre hpos⟩

end TraceTerm

end Langlands.TraceFormula.Ordinary
