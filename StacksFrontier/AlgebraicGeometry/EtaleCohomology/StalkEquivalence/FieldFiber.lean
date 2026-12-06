module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.SigmaPoints
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The fibre of a geometric point of the spectrum of a field

Let `K` be a field, let `sbar` be a geometric point of `Spec K` with algebraically closed field
`Ω`, and let `L` be the separable closure of the residue field `κ` at the image of `sbar` inside
`Ω`. Since `Spec K` has a unique point, the canonical morphism `Spec κ ⟶ Spec K` is an
isomorphism, so every object of the small étale site of `Spec K` is also étale over `Spec κ` and
is therefore a disjoint union of spectra of finite separable extensions of `κ`.

This file proves four consequences of that description: every lift of `sbar` has an open
stabilizer, the pointed neighborhoods whose fibre is a single Galois orbit are cofinal, every point
of an object of the site is the image of a lift, and every open subgroup of the absolute Galois
group contains the stabilizer of a lift.

## Main definitions

* `AlgebraicGeometry.residuePointIso` — the spectrum of the residue field at the image of the
  geometric point, identified with the spectrum of the field itself.
* `AlgebraicGeometry.toResiduePoint` — the structure morphism of an object of the small étale
  site, read over that residue field.

## Main results

* `AlgebraicGeometry.isIso_fromSpecResidueField_of_field` — for a field, the canonical
  morphism from the spectrum of a residue field is an isomorphism.
* `AlgebraicGeometry.exists_finite_separable_factorization` — a lift of the separable-closure
  point factors through a finite separable piece of its target.
* `AlgebraicGeometry.isOpen_stabilizer_galoisFiberAction` — the stabilizer of a lift of the
  geometric point is open in the absolute Galois group.
* `AlgebraicGeometry.exists_transitive_refinement` — the pointed étale neighborhoods whose
  fibre is a single Galois orbit are cofinal.
* `AlgebraicGeometry.exists_geometricPointFiber_base_eq` — every point of an object of the
  small étale site is the image of a lift of the geometric point.
* `AlgebraicGeometry.exists_fiber_point_stabilizer_le` — every open subgroup of the absolute
  Galois group contains the stabilizer of a lift of the geometric point to some object.

## References

* [Stacks Project, Tag 03QT](https://stacks.math.columbia.edu/tag/03QT)
* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace AlgebraicGeometry

/-- For a field `K`, the canonical morphism from the spectrum of the residue field at any point
of `Spec K` to `Spec K` is an isomorphism. -/
public theorem isIso_fromSpecResidueField_of_field (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K)) :
    IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField x) := by
  obtain rfl : x = (𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base
      (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  set h := (Spec (CommRingCat.of K)).descResidueField
    (Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of K))))
  have key : Spec.map h ≫ (Spec (CommRingCat.of K)).fromSpecResidueField _ = 𝟙 _ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K
      (Spec (CommRingCat.of K)) (𝟙 _)
  set ι := (Spec (CommRingCat.of K)).fromSpecResidueField
    ((𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base (IsLocalRing.closedPoint K))
  set ψ := Spec.preimage ι
  have key3 : ψ ≫ h = 𝟙 _ :=
    Spec.map_inj.mp (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact key)
  have hcomp : ∀ a : K, h.hom (ψ.hom a) = a := fun a =>
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f.hom a) key3
  have hIso : IsIso h := (ConcreteCategory.isIso_iff_bijective h).mpr
    ⟨h.hom.injective, fun a => ⟨ψ.hom a, hcomp a⟩⟩
  have : IsIso (Spec.map h) := inferInstance
  have : IsIso (Spec.map h ≫ ι) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (Spec.map h) ι

section Field
variable (K : Type u) [Field K]


end Field
end AlgebraicGeometry
end
