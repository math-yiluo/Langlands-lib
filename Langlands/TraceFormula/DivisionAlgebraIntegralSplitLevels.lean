import Langlands.Algebra.SplitOrderIntegralChart
import Langlands.Global.FiniteAlgebraAdelicCoordinates
import Langlands.Global.FiniteTypeIntegralFamily
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement

/-! # Common integral levels at the split places -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CentralSimple Langlands.GeneralLinearGroup Module

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "P" => Langlands.Global.FinitePlace F
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Dₚ" => fun p : P => PlaceGroupPoints F D (Sum.inr p)
private abbrev completedIntegerSubring (p : P) : Subring (FiniteCompletion F p) :=
  (p.adicCompletionIntegers F).toSubring

local notation "O" => completedIntegerSubring

/-- A division scalar extension gives a division-ring structure on the original
finite-dimensional algebra, with its original ring operations. -/
@[instance_reducible]
def divisionRing_of_divisionChart {K Δ : Type} [Field K] [Algebra F K] [DivisionRing Δ]
    [Algebra K Δ] (t : K ⊗[F] A ≃ₐ[K] Δ) : DivisionRing A := by
  let f : A →+* Δ := t.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A).toRingHom
  have hf : Function.Injective f :=
    t.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective)
  letI : IsDomain A := hf.isDomain f
  exact divisionRingOfFiniteDimensional F A

section Levels

variable [IsSimpleRing A] {n : ℕ}

local notation "b" => Module.finBasis F A
local notation "K" => FiniteCompletion F
local notation "β" => fun p : P => Basis.baseChange (K p) (Module.finBasis F A)
local notation "I" => Fin (Module.finrank F A)

private instance matrixModuleTopology (p : P) :
    IsModuleTopology (K p) (Matrix (Fin n) (Fin n) (K p)) :=
  inferInstanceAs (IsModuleTopology (K p) (Fin n → Fin n → K p))

private instance completedIntegerPID (p : P) : IsPrincipalIdealRing (O p) :=
  inferInstanceAs (IsPrincipalIdealRing (p.adicCompletionIntegers F))

private instance completedIntegerFraction (p : P) : IsFractionRing (O p) (K p) :=
  inferInstanceAs (IsFractionRing (p.adicCompletionIntegers F) (K p))

local instance finiteCoefficientTopology (p : P) :
    TopologicalSpace (CommAlgCat.of F (K p)) :=
  inferInstanceAs (TopologicalSpace (K p))

private theorem isOpen_linearLevel (G : GroupScheme (Spec (CommRingCat.of F))) {d : ℕ}
    (ρ : MatrixRepresentation G (Fin d)) (p : P) :
    IsOpen (LinearIntegralFamily.subgroup F G ρ p :
      Set (G.affinePoints (CommAlgCat.of F (K p)))) := by
  have hGL := GeneralLinear.continuous_affinePointsEquiv (Fin d)
    (CommRingCat.of F) (CommAlgCat.of F (K p))
  have hpost := G.continuous_affinePointPostcomp (CommAlgCat.of F (K p)) ρ.hom.hom
  have hρ := hGL.comp hpost
  change Continuous (ρ.affineMatrix (CommAlgCat.of F (K p))) at hρ
  exact (isOpen_integralSubgroup (Fin d) (O p) (Valued.isOpen_valuationSubring (K p))).preimage hρ

private def exceptionalLevel (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : P) :
    OpenSubgroup (PlaceGroupPoints F G (.inr p)) where
  toSubgroup := FiniteTypeIntegralFamily.subgroup F G p
  isOpen' := isOpen_linearLevel G (FiniteTypeIntegralFamily.representation F G) p

private theorem isCompact_exceptionalLevel (p : P) :
    IsCompact (exceptionalLevel D p : Set (Dₚ p)) :=
  FiniteTypeIntegralFamily.isCompact_subgroup F D p

private def locallyIntegralBasis (p : P) : Prop :=
  (∀ i j k : I, algebraMap F (K p) ((b).repr ((b) i * (b) j) k) ∈ O p) ∧
  (∀ i k : I, algebraMap F (K p) ((b).repr (regularTraceDualBasis (b) i) k) ∈ O p)

private theorem eventually_locallyIntegralBasis :
    ∀ᶠ p : P in cofinite, locallyIntegralBasis (A := A) p := by
  refine Eventually.and ?_ ?_
  · exact eventually_all.mpr fun i : I => eventually_all.mpr fun j : I =>
      eventually_all.mpr fun k : I => (algebraMap F (FiniteAdeles F) ((b).repr ((b) i * (b) j) k)).2
  · exact eventually_all.mpr fun i : I => eventually_all.mpr fun k : I =>
      (algebraMap F (FiniteAdeles F) ((b).repr (regularTraceDualBasis (b) i) k)).2

/-- Choose split charts that identify the integral span of a rational basis with the matrix
orders at all but finitely many places. The resulting levels are open and
compact, are uniformly integral, and contain the local coordinates of every
adelic point at almost all finite places. -/
theorem exists_compatibleSplitLevels {p₁ p₂ : Langlands.Global.FinitePlace F}
    (split : ∀ p : P, p ≠ p₁ → p ≠ p₂ → Nonempty (K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p))) :
    ∃ (S₀ : Finset P)
      (s : ∀ p : P, p ≠ p₁ → p ≠ p₂ → (K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p)))
      (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F D i)),
      p₁ ∈ S₀ ∧ p₂ ∈ S₀ ∧ IsUniformlyIntegral F D U ∧
      (∀ x : AdelicGroupPoints F D, ∀ᶠ p : P in cofinite, atPlace F D (.inr p) x ∈ U (.inr p)) ∧
      (∀ p : P, IsOpen (U (.inr p) : Set (Dₚ p)) ∧ IsCompact (U (.inr p) : Set (Dₚ p))) ∧
      (∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂), p ∉ S₀ →
        U (.inr p) = (integralSubgroup (Fin n) (O p)).comap
          ((finiteAlgebraPlaceUnitEquiv F A p).trans
            (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom) := by
  classical
  have hBad := eventually_cofinite.mp (eventually_locallyIntegralBasis (F := F) (A := A))
  let S : Finset P := insert p₁ (insert p₂ hBad.toFinset)
  have h₁ : p₁ ∈ S := Finset.mem_insert_self _ _
  have h₂ : p₂ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hgood (p : P) (hp : p ∉ S) : locallyIntegralBasis (A := A) p := by
    by_contra h
    apply hp
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hBad.mem_toFinset.mpr h))
  let s (p : P) (hp₁ : p ≠ p₁) (hp₂ : p ≠ p₂) :=
    integralSplitChart (b) (O p) (split p hp₁ hp₂).some
  let t (p : P) (hp : p ∉ S) := s p (fun he => hp (he.symm ▸ h₁)) (fun he => hp (he.symm ▸ h₂))
  let e (p : P) (hp : p ∉ S) := FiniteAlgebraUnits.PlaceChart.placeChart A p (t p hp)
  let U₀ (p : P) : Subgroup (Dₚ p) :=
    if hp : p ∉ S then (integralSubgroup (Fin n) (O p)).comap (e p hp).toMonoidHom
    else (exceptionalLevel D p).toSubgroup
  let U : ∀ i : Place F, Subgroup (PlaceGroupPoints F D i)
    | .inl _ => ⊤
    | .inr p => U₀ p
  have hsplit (p : P) (hp : p ∉ S) :
      U (.inr p) = (integralSubgroup (Fin n) (O p)).comap (e p hp).toMonoidHom := by
    simp only [U, U₀, dite_eq_left hp]
  have hcoord (p : P) (hp : p ∉ S) (x : Dₚ p) : x ∈ U (.inr p) ↔
      let y := finiteAlgebraPlaceUnitEquiv F A p x
      (∀ i : I, (β p).repr y.val i ∈ O p) ∧ (∀ i : I, (β p).repr (y⁻¹).val i ∈ O p) := by
    rw [hsplit p hp, Subgroup.mem_comap]
    let y := finiteAlgebraPlaceUnitEquiv F A p x
    have hchart : e p hp x = Units.mapEquiv (t p hp).toRingEquiv.toMulEquiv y := rfl
    change e p hp x ∈ integralSubgroup (Fin n) (O p) ↔ _
    rw [hchart, mem_integralSubgroup, ← map_inv]
    change (t p hp y.val ∈ (O p).matrix ∧ t p hp (y⁻¹).val ∈ (O p).matrix) ↔ _
    exact and_congr
      (integralSplitChart_mem_iff (b) (O p) _ (hgood p hp).1 (hgood p hp).2 y.val)
      (integralSplitChart_mem_iff (b) (O p) _ (hgood p hp).1 (hgood p hp).2 (y⁻¹).val)
  refine ⟨S, s, U, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · exact FiniteAlgebraAdelicCoordinates.isUniformlyIntegral_of_coordinates (b) U
      (S.eventually_cofinite_notMem.mono fun p hp x hx => (hcoord p hp x).mp hx)
  · intro x
    filter_upwards [S.eventually_cofinite_notMem,
      FiniteAlgebraAdelicCoordinates.eventuallyIntegral_finiteProjection (b) (finite F D x)]
      with p hp hx
    apply (hcoord p hp _).mpr
    have he := atFinitePlace_eq_finite F D p x
    change atPlace F D (.inr p) x = _ at he
    rw [he]
    exact hx
  · intro p
    by_cases hp : p ∉ S
    · rw [hsplit p hp]
      exact ⟨(isOpen_integralSubgroup (Fin n) (O p)
          (Valued.isOpen_valuationSubring (K p))).preimage (e p hp).continuous,
        (e p hp).toHomeomorph.isCompact_preimage.mpr (isCompact_integralSubgroup (Fin n) (O p)
          (isCompact_adicCompletionIntegers F p))⟩
    · change IsOpen (U₀ p : Set (Dₚ p)) ∧ IsCompact (U₀ p : Set (Dₚ p))
      simp only [U₀, dite_eq_right hp]
      exact ⟨(exceptionalLevel D p).isOpen, isCompact_exceptionalLevel (A := A) p⟩
  · intro p hp₁ hp₂ hp
    rw [hsplit p hp]
    rfl

end Levels

end Langlands.TraceFormula
