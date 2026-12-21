import Langlands.GroupScheme.Rational.SemistandardSpectralFinitenessProof
import Langlands.GroupScheme.Rational.SemistandardWeylTransporters
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.GroupScheme.Rational.EndpointReductions
import Langlands.Stabilization.Geometric.Frame
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! # Proper Levi subtraction for the ordinary trace formula -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

universe u v w

namespace Langlands.TraceFormula.Ordinary

/-- A connected group with a fixed maximal split torus, for indexing the sums over Levis. -/
structure LeviSystem (F : Type u) [Field F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive G
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G
  maximal : IsMaximalSplitTorus i

namespace LeviSystem

variable {F : Type u} [Field F]

/-- Use the group scheme of a component, including a component of a `KFamily`. -/
def ofComponent [CharZero F] (C : Stabilization.Geometric.Component F)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ C.G)
    (hi : IsMaximalSplitTorus i) : LeviSystem F :=
  ⟨C.G, C.reductive, T, i, hi⟩

variable (S : LeviSystem F)

/-- Literal semistandard Levi subgroup functors, ordered by inclusion. -/
abbrev Levi := SemistandardSpectralLevi S.i

instance leviFintype : Fintype S.Levi := by
  haveI := semistandardSpectralFiniteness F S.G S.reductive S.T S.i S.maximal
  haveI : Finite S.Levi := Finite.of_surjective
    (SemistandardSpectralIndex.toLevi (i := S.i)) (by
      rintro ⟨M, p, hp⟩
      exact ⟨p, Subtype.ext hp⟩)
  exact Fintype.ofFinite _

/-- The entire group is the Levi attached to the zero cocharacter. -/
def ambient : S.Levi :=
  ⟨⊤, SemistandardSpectralIndex.ofCocharacter S.reductive 0, by
    change Dynamic.centralizer (CommGroupScheme.groupHom (0 : cocharacterLattice S.T) ≫ S.i) = ⊤
    rw [groupHom_zero_comp_eq_trivialCocharacter, Dynamic.centralizer_trivialCocharacter]⟩

theorem le_ambient (M : S.Levi) : M ≤ S.ambient :=
  show M.val ≤ ⊤ from fun _ => le_top

theorem minimal_le (M : S.Levi) : torusCentralizer S.i ≤ M.val :=
  semistandardLeviCentralizerContainment_of_dynamicCoverage
    semistandardSpectralDynamicCoverage F S.G S.reductive S.T S.i S.maximal M

/-- Order of the image of the rational normalizer in `M` in the relative Weyl group. -/
def weylOrder (M : S.Levi) : ℕ := Nat.card (semistandardLeviRelativeWeylSubgroup S.i M)

theorem weylOrder_pos (M : S.Levi) : 0 < S.weylOrder M := by
  have := S.reductive.finite_relativeWeylGroup S.i S.maximal
  exact Nat.card_pos

theorem weylOrder_ambient : S.weylOrder S.ambient = Nat.card (relativeWeylGroup S.i) := by
  have h : semistandardLeviRelativeWeylSubgroup S.i S.ambient = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n, Subgroup.mem_top _, rfl⟩
  unfold weylOrder
  rw [h]
  exact Nat.card_congr (Subgroup.topEquiv.toEquiv)

/-- The factor `|W₀ᴹ| / |W₀ᴸ|` for `M ≤ L`. -/
def weight (L M : S.Levi) : ℂ := (S.weylOrder M : ℂ) / S.weylOrder L

theorem weylOrder_ne (M : S.Levi) : (S.weylOrder M : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (S.weylOrder_pos M).ne'

@[simp] theorem weight_self (L : S.Levi) : S.weight L L = 1 :=
  div_self (S.weylOrder_ne L)

theorem weight_mul (L N M : S.Levi) : S.weight L N * S.weight N M = S.weight L M := by
  unfold weight
  rw [mul_comm, div_mul_div_cancel₀ (S.weylOrder_ne N)]

variable {S} {H : S.Levi → Type v}

/-- Subtract contributions of proper Levis, with tests lifted from their invariant images.
The coefficient is `weight` globally and constant one for local weighted characters. -/
def subtractProper (c : S.Levi → S.Levi → ℂ)
    (φ : ∀ L M : S.Levi, M < L → H L → H M) (J : ∀ L, H L → ℂ) : ∀ L, H L → ℂ :=
  wellFounded_lt.fix (C := fun L => H L → ℂ) fun L prev f =>
    J L f - ∑ M : S.Levi, if h : M < L then c L M * prev M h (φ L M h f) else 0

theorem subtractProper_eq (c : S.Levi → S.Levi → ℂ)
    (φ : ∀ L M : S.Levi, M < L → H L → H M) (J : ∀ L, H L → ℂ) (L : S.Levi) (f : H L) :
    subtractProper c φ J L f = J L f - ∑ M : S.Levi,
      if h : M < L then c L M * subtractProper c φ J M (φ L M h f) else 0 := by
  unfold subtractProper
  rw [WellFounded.fix_eq]

/-- Absolute summation commutes with proper Levi subtraction. -/
theorem hasSum_subtractProper {I : Type w} (c : S.Levi → S.Levi → ℂ)
    (φ : ∀ L M : S.Levi, M < L → H L → H M)
    (J : ∀ L, H L → ℂ) (A : I → ∀ L, H L → ℂ)
    (hJ : ∀ L f, HasSum (fun t => A t L f) (J L f)) (L : S.Levi) (f : H L) :
    HasSum (fun t => subtractProper c φ (A t) L f) (subtractProper c φ J L f) := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    simp only [subtractProper_eq c φ J L, subtractProper_eq c φ (A _) L]
    refine (hJ L f).sub (hasSum_sum (s := Finset.univ) ?_)
    intro M _
    by_cases h : M < L
    · simp only [dite_eq_left h]
      exact (ih M h (φ L M h f)).mul_left (c L M)
    · simp only [dite_eq_right h]
      exact hasSum_zero

/-- Comparison on related tests. The relations can express equality of invariant images,
or compatibility with a change of the set of places. -/
theorem subtractProper_compare {K : S.Levi → Type w} (c : S.Levi → S.Levi → ℂ)
    (φ : ∀ L M : S.Levi, M < L → H L → H M)
    (ψ : ∀ L M : S.Levi, M < L → K L → K M)
    (J : ∀ L, H L → ℂ) (J' : ∀ L, K L → ℂ)
    (R : ∀ L, H L → K L → Prop)
    (hJ : ∀ L f g, R L f g → J L f = J' L g)
    (hφ : ∀ L M h f g, R L f g → R M (φ L M h f) (ψ L M h g))
    (L : S.Levi) (f : H L) (g : K L) (h : R L f g) :
    subtractProper c φ J L f = subtractProper c ψ J' L g := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rw [subtractProper_eq, subtractProper_eq, hJ L f g h]
    congr 1
    refine Finset.sum_congr rfl fun M _ => ?_
    split
    · next hML => rw [ih M hML _ _ (hφ L M hML f g h)]
    · rfl

/-- Independence of the lift of a proper-Levi test, given factorization on each smaller
Levi. Only its already subtracted distribution has to factor. -/
theorem subtractProper_lift {Q : S.Levi → Type w} (c : S.Levi → S.Levi → ℂ)
    (φ ψ : ∀ L M : S.Levi, M < L → H L → H M)
    (J : ∀ L, H L → ℂ) (q : ∀ L, H L → Q L)
    (hφ : ∀ L M h f, q M (φ L M h f) = q M (ψ L M h f))
    (hI : ∀ M, M < S.ambient → ∀ f g, q M f = q M g →
      subtractProper c φ J M f = subtractProper c φ J M g)
    (L : S.Levi) (f : H L) : subtractProper c φ J L f = subtractProper c ψ J L f := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rw [subtractProper_eq, subtractProper_eq]
    congr 1
    refine Finset.sum_congr rfl fun M _ => ?_
    split
    · next hML =>
        rw [hI M (hML.trans_le (S.le_ambient L)) _ _ (hφ L M hML f), ih M hML]
    · rfl

end LeviSystem
end Langlands.TraceFormula.Ordinary
