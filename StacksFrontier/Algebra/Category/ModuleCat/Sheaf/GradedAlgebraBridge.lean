module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Homomorphisms of sheaves of graded algebras, and universal graded algebras

Let `R` be a sheaf of rings on a site. A sheaf of `ℤ`-graded `R`-algebras is a
`SheafOfModules.GradedAlgebra R`: a family of homogeneous pieces with a sectionwise bilinear,
restriction-compatible multiplication and a global degree-zero unit. This file adds two layers
on top of that structure.

The first is the category of such algebras. A homomorphism acts degreewise and preserves
products of homogeneous local sections; it is *not* required to preserve the distinguished
unit, matching the source. The unital homomorphisms of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback` are the subclass that
does, and `UnitalHom.toHom` is the forgetful map.

The second is the tensor and symmetric instances of the universal property `IsUniversal` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback`. All three universal
properties of Section 17.21 have the same shape: fix a property `P` of a degree-one generator
`M ⟶ B.piece 1`, and ask for an algebra which has `P` and is initial among those that do.
`IsUniversal P` is that shape, with the `desc`/`desc_unique`/`pieceIso` API proved once; the
instances are `P = fun _ _ => True` (tensor), `P = SquareZero` (exterior, which is
`IsExteriorAlgebra`) and `P = PairwiseCommutes` (symmetric), and the first and third are
defined here.

That second layer is what makes a statement about *the* exterior or symmetric algebra of `M`
expressible without constructing one. A consumer takes `(A, ι, hA : IsUniversal P A ι)` as
hypotheses instead of a term, which is strictly stronger than a statement about one chosen
algebra, and `IsUniversal.pieceIso` and `IsUniversal.descIsIso` say the hypotheses pin the
algebra down up to a unique isomorphism, so nothing is lost by not naming it.

## Main definitions

* `SheafOfModules.GradedAlgebra.Hom` is a homomorphism of sheaves of graded algebras, with
  `Hom.id`, `Hom.comp` and the resulting `Category` instance.
* `SheafOfModules.GradedAlgebra.homOfPieceIso`, `invOfPieceIso` and `isoOfPieceIso` assemble a
  degreewise family of isomorphisms of the homogeneous pieces into an isomorphism of sheaves of
  graded algebras.
* `SheafOfModules.GradedAlgebra.UnitalHom.toHom` forgets preservation of the unit, and
  `UnitalHom.ofHom` recovers it from the global form of the unit law.
* `SheafOfModules.GradedAlgebra.UnitalHom.inverse` is the inverse of a unital homomorphism which
  is an isomorphism in every degree: the degreewise inverses are again multiplicative and
  unital, so a degreewise isomorphism of sheaves of graded algebras is an isomorphism.
* `SheafOfModules.GradedAlgebra.PairwiseCommutes` says any two degree-one local sections in the
  image of a generator commute.
* `SheafOfModules.GradedAlgebra.IsTensorAlgebra` and `IsSymmetricAlgebra` are the tensor and
  symmetric instances of `IsUniversal`.

## Main results

* `SheafOfModules.GradedAlgebra.UnitalHom.sectionsMap_one` and `UnitalHom.map_one_iff` identify
  the sectionwise unit law with the single global equation
  `sectionsMap (g.app 0) A.one = B.one`.
* `SheafOfModules.GradedAlgebra.IsTensorAlgebra.isUniversal`,
  `IsExteriorAlgebra.isUniversal` and `IsSymmetricAlgebra.isUniversal` exhibit the three
  universal properties as instances of `IsUniversal`, so the `desc`/`desc_unique`/`pieceIso`
  API of `ExteriorAlgebraPullback` applies to each of them.
* `SheafOfModules.GradedAlgebra.UnitalHom.comp_inverse` and `UnitalHom.inverse_comp`: the
  degreewise inverse is a two-sided inverse, and
  `SheafOfModules.GradedAlgebra.UnitalHom.isIso_comp_app` says a composite is invertible in a
  degree in which both factors are.
* `SheafOfModules.GradedAlgebra.IsUniversal.ofDegreewiseIso`: a universal property of a sheaf of
  graded algebras transports along a unital homomorphism that is invertible in every degree, and
  `SheafOfModules.GradedAlgebra.SquareZero.compUnitalHom` supplies the square-zero hypothesis
  that transport needs for the exterior case.
* `SheafOfModules.GradedAlgebra.eq_smul_one_of_isoUnit`: if degree zero of `A` is isomorphic to
  the structure sheaf by an isomorphism carrying the algebra unit to `1`, then every degree-zero
  local section is its own image times the unit.

## Implementation notes

The base is an arbitrary sheaf of rings on an arbitrary site, with the universes of the site,
the ring and the homogeneous pieces independent, exactly as in `GradedAlgebra` itself. The sole
exception is `eq_smul_one_of_isoUnit`, where the target `SheafOfModules.unit R` has its sections
in the ring universe and so forces the piece universe to equal the ring universe. That is not a
restriction of the statement being formalized: the source's degree-zero identification is with
the structure sheaf, whose sections are the ring's.

`IsTensorAlgebra` and `IsSymmetricAlgebra` are defined as instances of `IsUniversal` rather
than spelled out, so that the universal-property API applies to them without a bridge; the
`isUniversal` theorems of their namespaces are the identity, and exist only to let dot
notation find that API.

`isoOfPieceIso` asks multiplicativity only of the forward maps: the inverse family is
multiplicative automatically, which is `invOfPieceIso`. Without it every consumer that has a
degreewise comparison has to prove the same equation twice, once in each direction.

`Hom` does not require preservation of the unit, so `Hom` and `UnitalHom` are genuinely
different notions and neither is a sub-bundle of the other as a structure; `UnitalHom.toHom`
and `UnitalHom.ofHom` relate them. The category instance is on `Hom`, because that is the
category the source forms.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory

universe t a v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-! ### Homomorphisms and the category of sheaves of graded algebras -/

namespace Hom

variable {A B D : GradedAlgebra.{t, a} R}

end Hom

/-- Local sections are returned by `f` followed by `g` when `f ≫ g` is the identity. -/
private theorem app_comp_apply_of_comp_eq_id {X Y : SheafOfModules.{a} R} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g = 𝟙 X) (U : Cᵒᵖ) (z : X.val.obj U) : g.val.app U (f.val.app U z) = z :=
  congrArg (fun k : X ⟶ X => k.val.app U z) h

/-! ### Assembling an isomorphism out of degreewise isomorphisms

An isomorphism of sheaves of graded algebras is no more than a family of isomorphisms of the
homogeneous pieces which is multiplicative on homogeneous local sections: the inverse family is
multiplicative for free. `isoOfPieceIso` is that assembly. -/

section PieceIso

variable {A B : GradedAlgebra.{t, a} R} (e : ∀ n : ℤ, A.piece n ≅ B.piece n)

end PieceIso

/-! ### Unital homomorphisms, and the global form of the unit law -/

namespace UnitalHom

variable {A B : GradedAlgebra.{t, a} R}

end UnitalHom

/-! ### Degreewise invertible homomorphisms of sheaves of graded algebras -/

section DegreewiseIso

variable {A B D : GradedAlgebra.{t, a} R}

variable {M : SheafOfModules.{a} R}

end DegreewiseIso

/-! ### The universal properties of the tensor, exterior and symmetric algebras -/

variable {M : SheafOfModules.{a} R}

/-- A degree-one generator has pairwise commuting image if any two local sections of `M` have
commuting products in the algebra. -/
def PairwiseCommutes {A : GradedAlgebra.{t, a} R} (ι : M ⟶ A.piece 1) : Prop :=
  ∀ (U : Cᵒᵖ) (s u : M.val.obj U),
    (A.mul 1 1).app U (ι.val.app U s) (ι.val.app U u) =
      (A.mul 1 1).app U (ι.val.app U u) (ι.val.app U s)

/-- The universal property of the symmetric algebra on `M`: the quotient of the tensor algebra
by the commutators of degree-one local sections, presented by its universal property. -/
def IsSymmetricAlgebra (A : GradedAlgebra.{t, a} R) (ι : M ⟶ A.piece 1) : Prop :=
  IsUniversal (fun _ κ => PairwiseCommutes κ) A ι

namespace IsExteriorAlgebra

variable {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}

end IsExteriorAlgebra

namespace IsSymmetricAlgebra

variable {A B : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} {κ : M ⟶ B.piece 1}

/-- A symmetric algebra is universal for `PairwiseCommutes`. -/
theorem isUniversal (hA : IsSymmetricAlgebra A ι) :
    IsUniversal (fun _ κ => PairwiseCommutes κ) A ι := hA

/-- Two symmetric algebras of the same sheaf of modules are canonically isomorphic in every
degree: the symmetric powers of `M` are well defined up to canonical isomorphism. -/
noncomputable def pieceIso (hA : IsSymmetricAlgebra A ι) (hB : IsSymmetricAlgebra B κ) (n : ℤ) :
    A.piece n ≅ B.piece n :=
  hA.isUniversal.pieceIso hB.isUniversal n

end IsSymmetricAlgebra

namespace IsTensorAlgebra

variable {A B : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} {κ : M ⟶ B.piece 1}

end IsTensorAlgebra

/-! ### Degree zero -/

/-- If degree zero of a sheaf of graded algebras is isomorphic to the structure sheaf by an
isomorphism carrying the algebra unit to `1`, then every degree-zero local section is its own
image times the unit: degree zero is free of rank one on the unit.

The scalar is taken as a separate argument `r` together with `hr`, rather than written as
`e.hom.val.app U x` in the conclusion, so that the scalar action is the one of
`R.obj.obj U` on `(A.piece 0).val.obj U` as stated. Written the other way the left-hand
factor has type `(unit R).val.obj U`, which is the ring of sections only up to unfolding
`SheafOfModules.unit`, and instance search for the action does not unfold it. -/
theorem eq_smul_one_of_isoUnit (A : GradedAlgebra.{t, t} R)
    (e : A.piece 0 ≅ SheafOfModules.unit R)
    (he : ∀ U : Cᵒᵖ, e.hom.val.app U (A.one.eval U) = (1 : R.obj.obj U))
    (U : Cᵒᵖ) (x : (A.piece 0).val.obj U) (r : R.obj.obj U)
    (hr : e.hom.val.app U x = r) :
    r • A.one.eval U = x := by
  refine Function.LeftInverse.injective
    (fun y => app_comp_apply_of_comp_eq_id _ _ e.hom_inv_id U y) ?_
  rw [map_smul, he, hr]
  exact _root_.mul_one r

/-- Degree zero of a sheaf of graded algebras whose degree-zero piece is isomorphic to the
structure sheaf, by an isomorphism carrying the unit to `1`, is generated by the unit. -/
theorem exists_smul_one_of_isoUnit (A : GradedAlgebra.{t, t} R)
    (e : A.piece 0 ≅ SheafOfModules.unit R)
    (he : ∀ U : Cᵒᵖ, e.hom.val.app U (A.one.eval U) = (1 : R.obj.obj U))
    (U : Cᵒᵖ) (x : (A.piece 0).val.obj U) :
    ∃ r : R.obj.obj U, r • A.one.eval U = x :=
  ⟨_, eq_smul_one_of_isoUnit A e he U x _ rfl⟩

end SheafOfModules.GradedAlgebra
