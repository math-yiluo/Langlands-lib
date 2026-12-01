import Langlands.TraceFormula.NormOneCentralizerProjection

/-! # Norm-one centralizers of matching rational points -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands

section SplitQuotient

variable {C D X Y : Type*} [Group C] [Group D] [Group X] [Group Y]
  [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  (e : C ≃ₜ* D) (p : C →ₜ* X) (q : D →ₜ* Y)
  (hker : ∀ c : C, p c = 1 ↔ q (e c) = 1)

include hker in
private theorem eq_projection_of_eq {z w : C} (h : q (e z) = q (e w)) : p z = p w := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact (hker (z * w⁻¹)).mpr (by simp only [map_mul, map_inv, h, mul_inv_cancel])

/-- An equivalence carrying the kernels of two continuous split projections onto one another
induces an equivalence of their quotient groups. -/
def continuousMulEquivOfSplitProjections (i : X →ₜ* C) (j : Y →ₜ* D)
    (hi : Function.LeftInverse p i) (hj : Function.LeftInverse q j) : X ≃ₜ* Y := by
  let f := q.comp ((ContinuousMonoidHom.toContinuousMonoidHom e).comp i)
  let g := p.comp ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp j)
  have hker' (z : D) : q z = 1 ↔ p (e.symm z) = 1 := by
    rw [hker (e.symm z), e.apply_symm_apply]
  refine { toFun := f, invFun := g, map_mul' := f.map_mul
           continuous_toFun := f.continuous, continuous_invFun := g.continuous
           left_inv := ?_, right_inv := ?_ }
  · intro x
    calc
      g (f x) = p (i x) := by
        apply eq_projection_of_eq e p q hker
        change q (e (e.symm (j (f x)))) = q (e (i x))
        rw [e.apply_symm_apply, hj]
        rfl
      _ = x := hi x
  · intro y
    calc
      f (g y) = q (j y) := by
        apply eq_projection_of_eq e.symm q p hker'
        change p (e.symm (e (i (g y)))) = p (e.symm (j y))
        rw [e.symm_apply_apply, hi]
        rfl
      _ = y := hj y

end SplitQuotient

section Centralizers

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (r : RationalGroupPoints F G) (s : RationalGroupPoints F H)

local notation "C" => Subgroup.centralizer (Set.singleton (rational F G r))
local notation "D" => Subgroup.centralizer (Set.singleton (rational F H s))
local notation "N" => twistedCentralizer (MonoidHom.id (normOneSubgroup F G)) (rationalNormOne F G r)
local notation "M" => twistedCentralizer (MonoidHom.id (normOneSubgroup F H)) (rationalNormOne F H s)

private theorem exists_normOneComparison
    (p : CanonicalCentralizerProjection r) (q : CanonicalCentralizerProjection s)
    (e : C ≃ₜ* D) (eQ : Subgroup.centralizer {r} ≃* Subgroup.centralizer {s})
    (hpos : ((canonicalSubgroup F G).subgroupOf C).map e.toMonoidHom =
      (canonicalSubgroup F H).subgroupOf D)
    (hprincipal : ∀ x, e (principalCentralizer r x) = principalCentralizer s (eQ x)) :
    ∃ e₁ : N ≃ₜ* M, ((rationalNormOneSubgroup F G).subgroupOf N).map e₁.toMonoidHom =
      (rationalNormOneSubgroup F H).subgroupOf M := by
  have hmap : p.projection.toMonoidHom.ker.map e.toMonoidHom = q.projection.toMonoidHom.ker := by
    rw [p.ker_eq, q.ker_eq]
    exact hpos
  have hk (z : C) : p.projection z = 1 ↔ q.projection (e z) = 1 := by
    change z ∈ p.projection.toMonoidHom.ker ↔ e z ∈ q.projection.toMonoidHom.ker
    rw [← hmap]
    refine ⟨fun hz => ⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    have hz : w = z := e.injective hwz
    exact hz ▸ hw
  let eN := continuousMulEquivOfSplitProjections e p.projection q.projection hk
    (normOneCentralizerInclusion r) (normOneCentralizerInclusion s) p.after_inclusion q.after_inclusion
  have hNat (z : Subgroup.centralizer {r}) :
      eN (principalNormOneCentralizer r z) = principalNormOneCentralizer s (eQ z) := by
    change q.projection (e (normOneCentralizerInclusion r (principalNormOneCentralizer r z))) = _
    rw [normOneCentralizerInclusion_principal, hprincipal, q.principal]
  refine ⟨eN, ?_⟩
  rw [← range_principalNormOneCentralizer r, ← range_principalNormOneCentralizer s]
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨eQ x, (hNat x).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨principalNormOneCentralizer r (eQ.symm y), ⟨eQ.symm y, rfl⟩, ?_⟩
    change eN (principalNormOneCentralizer r (eQ.symm y)) = principalNormOneCentralizer s y
    rw [hNat, eQ.apply_symm_apply]

end Centralizers

variable (F : Type) [Field F] [NumberField F] (n : ℕ)
  (A : Type) [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]

local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "Dₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance matchingNormOneMatrixGroupIsAffine : IsAffine (GLₙ).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance matchingNormOneMatrixGroupFiniteType : LocallyOfFiniteType (GLₙ).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

variable (r : RationalGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
  (r' : RationalGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))

local notation "N" => twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) (rationalNormOne F GLₙ r)
local notation "N'" => twistedCentralizer (MonoidHom.id (normOneSubgroup F Dₐ)) (rationalNormOne F Dₐ r')

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- The norm-one adelic centralizers of matching rational points are isomorphic, with their
principal rational subgroups identified. -/
theorem exists_matchingNormOneCentralizerHomeomorph (hn : 0 < n) (hG : IsConnectedReductive GLₙ)
    (hD : IsConnectedReductive Dₐ)
    (h : IsMatchingRationalPair F n A r r') :
    ∃ e : N ≃ₜ* N', ((rationalNormOneSubgroup F GLₙ).subgroupOf N).map e.toMonoidHom =
      (rationalNormOneSubgroup F Dₐ).subgroupOf N' := by
  let p := canonicalCentralizerProjection (F := F) (G := GLₙ) r hG
  let q := canonicalCentralizerProjection (F := F) (G := Dₐ) r' hD
  exact exists_normOneComparison (F := F) (G := GLₙ) (H := Dₐ) r r' p q
    (matchingAdelicCentralizerHomeomorph F n A r r' h) (matchingRationalCentralizerEquiv F n A r r' h)
    (matchingAdelicCentralizerHomeomorph_map_positive F n A hn hD r r' h)
    (matchingAdelicCentralizerHomeomorph_principal F n A r r' h)

end Langlands.TraceFormula
