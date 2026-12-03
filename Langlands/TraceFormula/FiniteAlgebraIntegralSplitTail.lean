import Langlands.Algebra.SplitOrderIntegralChart
import Langlands.Global.FiniteAlgebraAdelicCoordinates
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.TraceFormula.RestrictedTensor.Tail
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-! # Integral split levels off a finite set of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CentralSimple Langlands.GeneralLinearGroup Module
open FiniteAlgebraUnits.PlaceChart

private abbrev P (F : Type) [Field F] [NumberField F] := Langlands.Global.FinitePlace F

private abbrev G (F A : Type) [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] :=
  FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

private abbrev Gₚ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] (p : P F) :=
  PlaceGroupPoints F (G F A) (.inr p)

private abbrev Bₚ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] (p : P F) :=
  FiniteCompletion F p ⊗[F] A

private abbrev Oₚ (F : Type) [Field F] [NumberField F] (p : P F) : Subring (FiniteCompletion F p) :=
  (p.adicCompletionIntegers F).toSubring

private instance completedIntegerPID {F : Type} [Field F] [NumberField F] (p : P F) :
    IsPrincipalIdealRing (Oₚ F p) :=
  inferInstanceAs (IsPrincipalIdealRing (p.adicCompletionIntegers F))

private instance completedIntegerFraction {F : Type} [Field F] [NumberField F] (p : P F) :
    IsFractionRing (Oₚ F p) (FiniteCompletion F p) :=
  inferInstanceAs (IsFractionRing (p.adicCompletionIntegers F) (FiniteCompletion F p))

/-- Given split charts outside a finite set of places, one can enlarge the set and adjust the
charts outside it so that their matrix orders equal the integral span of a fixed rational basis.
The compact open levels are uniformly integral and contain almost every component of each
adelic point. -/
def FiniteAlgebraIntegralSplitTailStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSimpleRing A] (r : ℕ) (Ω : Finset (P F))
    (_s : ∀ p : P F, p ∉ Ω → Bₚ F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)),
    ∃ (S : Finset (P F)) (t : ∀ p : P F, p ∉ S → Bₚ F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
      (U : ∀ p : P F, OpenSubgroup (Gₚ F A p)),
      Ω ⊆ S ∧ (∀ p, IsCompact (U p : Set (Gₚ F A p))) ∧
      IsUniformlyIntegral F (G F A) (extendFinite F (G F A) fun p => (U p).toSubgroup) ∧
      (∀ a : AdelicGroupPoints F (G F A),
        ∀ᶠ p : P F in cofinite, atPlace F (G F A) (.inr p) a ∈ U p) ∧
      (∀ p (hp : p ∉ S), U p = integralOpenSubgroup A p r (t p hp)) ∧
      ∀ p (hp : p ∉ S) (x : Bₚ F A p), t p hp x ∈ (Oₚ F p).matrix ↔
        ∀ i, ((Module.finBasis F A).baseChange (FiniteCompletion F p)).repr x i ∈ Oₚ F p

set_option maxHeartbeats 3000000 in
/-- The multiplication coefficients and the regular-trace dual coordinates are integral off a
finite set. Adjust the matrix chart there via its column lattice. -/
theorem finiteAlgebraIntegralSplitTail : FiniteAlgebraIntegralSplitTailStatement := by
  intro F A _ _ _ _ _ _ r Ω s
  classical
  let b := Module.finBasis F A
  let I := Fin (Module.finrank F A)
  let C (p : P F) : Prop :=
    (∀ i j k : I, algebraMap F (FiniteCompletion F p) (b.repr (b i * b j) k) ∈ Oₚ F p) ∧
    (∀ i k : I, algebraMap F (FiniteCompletion F p) (b.repr (regularTraceDualBasis b i) k) ∈ Oₚ F p)
  have hC : ∀ᶠ p : P F in cofinite, C p := by
    refine Eventually.and ?_ ?_
    · exact eventually_all.mpr fun i : I => eventually_all.mpr fun j : I =>
        eventually_all.mpr fun k : I => (algebraMap F (FiniteAdeles F) (b.repr (b i * b j) k)).2
    · exact eventually_all.mpr fun i : I => eventually_all.mpr fun k : I =>
        (algebraMap F (FiniteAdeles F) (b.repr (regularTraceDualBasis b i) k)).2
  have hbad := eventually_cofinite.mp hC
  let S := Ω ∪ hbad.toFinset
  have hΩ : Ω ⊆ S := Finset.subset_union_left
  have hgood (p : P F) (hp : p ∉ S) : C p := by
    by_contra h
    exact hp (Finset.mem_union_right _ (hbad.mem_toFinset.mpr h))
  let t (p : P F) (hp : p ∉ S) :=
    integralSplitChart b (Oₚ F p) (s p (fun h => hp (hΩ h)))
  have ht (p : P F) (hp : p ∉ S) (x : Bₚ F A p) : t p hp x ∈ (Oₚ F p).matrix ↔
      ∀ i, (b.baseChange (FiniteCompletion F p)).repr x i ∈ Oₚ F p :=
    integralSplitChart_mem_iff b (Oₚ F p) _ (hgood p hp).1 (hgood p hp).2 x
  have hlevel (p : P F) : ∃ K : OpenSubgroup (Gₚ F A p), IsCompact (K : Set (Gₚ F A p)) := by
    let : TotallyDisconnectedSpace (Gₚ F A p) := totallyDisconnectedSpace A p
    obtain ⟨K, hK, _⟩ := RestrictedTensor.exists_compact_openSubgroup_subset
      (U := Set.univ) (Filter.univ_mem : Set.univ ∈ nhds (1 : Gₚ F A p))
    exact ⟨K, hK⟩
  let U (p : P F) := if hp : p ∉ S then integralOpenSubgroup A p r (t p hp) else (hlevel p).choose
  have hU (p : P F) (hp : p ∉ S) : U p = integralOpenSubgroup A p r (t p hp) := by
    simp only [U, dite_eq_left hp]
  have hcoord (p : P F) (hp : p ∉ S) (x : Gₚ F A p) : x ∈ U p ↔
      let y := FiniteAlgebraAdelicCoordinates.localUnits b p x
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr y.val i ∈ Oₚ F p) ∧
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr (y⁻¹).val i ∈ Oₚ F p) := by
    rw [hU p hp]
    let y := FiniteAlgebraAdelicCoordinates.localUnits b p x
    change Units.mapEquiv (t p hp).toRingEquiv.toMulEquiv y ∈
      integralSubgroup (Fin (r + 1)) (Oₚ F p) ↔ _
    rw [mem_integralSubgroup, ← map_inv]
    change (t p hp y.val ∈ (Oₚ F p).matrix ∧ t p hp (y⁻¹).val ∈ (Oₚ F p).matrix) ↔ _
    exact and_congr (ht p hp y.val) (ht p hp (y⁻¹).val)
  refine ⟨S, t, U, hΩ, ?_, ?_, ?_, hU, ht⟩
  · intro p
    by_cases hp : p ∉ S
    · rw [hU p hp]
      exact isCompact_integralOpenSubgroup A p r (t p hp)
    · simpa only [U, dite_eq_right hp] using (hlevel p).choose_spec
  · exact FiniteAlgebraAdelicCoordinates.isUniformlyIntegral_of_coordinates b
      (extendFinite F (G F A) fun p => (U p).toSubgroup)
      (S.eventually_cofinite_notMem.mono fun p hp x hx => (hcoord p hp x).mp hx)
  · intro a
    filter_upwards [S.eventually_cofinite_notMem,
      FiniteAlgebraAdelicCoordinates.eventuallyIntegral_finiteProjection b (finite F (G F A) a)]
      with p hp ha
    apply (hcoord p hp _).mpr
    have he := atFinitePlace_eq_finite F (G F A) p a
    change atPlace F (G F A) (.inr p) a = _ at he
    rw [he]
    exact ha

end Langlands.TraceFormula
