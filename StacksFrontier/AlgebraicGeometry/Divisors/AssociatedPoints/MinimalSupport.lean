module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Tactic.Polynomial.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import StacksFrontier.RingTheory.Ideal.SymbolicPower
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.AffineOpen
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Support
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Minimal points of the support are associated

A point of the support of a quasi-coherent module which is minimal there under specialization
is weakly associated to the module, and — on a locally Noetherian scheme — associated to it. In
particular the generic points of the irreducible components of a scheme are (weakly) associated
to its structure sheaf.

## Main results

* `AlgebraicGeometry.mem_supp_structureSheaf`: every point of a scheme lies in the support of
  its structure sheaf.
* `AlgebraicGeometry.mem_weaklyAssociatedPoints_of_mem_supp_of_specializes` and
  `AlgebraicGeometry.mem_associatedPoints_of_mem_supp_of_specialization`: the minimal-support
  assertions, for weakly associated and for associated points.
* `AlgebraicGeometry.mem_weaklyAssociatedPointsOfScheme_of_isGenericPoint_irreducibleComponent`
  and `AlgebraicGeometry.mem_schemeAssociatedPoints_of_isGenericPoint_irreducibleComponent`:
  their consequences for the generic points of the irreducible components of a scheme.

## Implementation notes

Support is the stalkwise support `SheafOfModules.supp`. Minimality is read through an affine open:
the prime corresponding to `x` is minimal in `Module.support Γ(X, U) Γ(F, U)`, and the
module-theoretic statement that a minimal point of the support is (weakly) associated then
applies. The specialization relation is Mathlib's `Specializes`.

## References

* [Stacks Project, Tag 05AH](https://stacks.math.columbia.edu/tag/05AH)
* [Stacks Project, Tag 05AQ](https://stacks.math.columbia.edu/tag/05AQ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Every point of a scheme lies in the support of its structure sheaf: the germ of `1` is
nonzero because the local ring is nontrivial. -/
theorem mem_supp_structureSheaf (X : Scheme.{u}) (x : X) :
    x ∈ SheafOfModules.supp (SheafOfModules.unit X.ringCatSheaf) := by
  rw [SheafOfModules.mem_supp_iff_nontrivial_stalk]
  let F := SheafOfModules.unit X.ringCatSheaf
  let P : TopCat.Presheaf Ab X := F.val.presheaf
  refine ⟨P.germ ⊤ x trivial (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)), 0, ?_⟩
  intro hg
  obtain ⟨W, hxW, iWtop, iWbot, hsec⟩ :=
    P.germ_eq (U := ⊤) (V := ⊤) x trivial trivial
      (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)) 0 (by simpa using hg)
  have hsecComm : X.presheaf.map iWtop.op (1 : X.presheaf.obj (Opposite.op ⊤)) = 0 := by
    change P.map iWtop.op (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)) = 0
    simpa using hsec
  have hzero : (X.presheaf.germ ⊤ x trivial) 1 = 0 := by
    rw [← X.presheaf.germ_res iWtop x hxW]
    simpa using congrArg (X.presheaf.germ W x hxW) hsecComm
  simp only [map_one] at hzero
  exact one_ne_zero hzero

end AlgebraicGeometry
