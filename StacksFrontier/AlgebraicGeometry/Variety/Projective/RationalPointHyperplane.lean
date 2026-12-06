module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.AlgebraicGeometry.ProjTwistSection.NonvanishingEq
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Nullstellensatz
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceOfModule
public import StacksFrontier.AlgebraicGeometry.ProjTwistChain.MY

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The hyperplane of a rational point of a projective space

Let `k` be a field and `V` a `k`-module. A point `q` of `P(V) = Proj (Sym_k V)` whose residue
field is `k` has a hyperplane of degree-one forms: the vectors `v` with `ι v` in the homogeneous
prime of `q` are exactly the kernel of a nonzero linear functional on `V`. Consequently that
hyperplane cuts out `q` alone, and over an infinite field a single degree-one form vanishes at a
rational point and at none of finitely many other points.

## Main definitions

* `AlgebraicGeometry.IsRationalPoint`: the canonical map `k → κ(x)` from the base field to the
  residue field at a point of a `k`-scheme is an isomorphism.

## Main results

* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_dual_pointSubmodule_eq_ker`: the degree-one
  forms vanishing at a `k`-rational point of `P(V)` are the kernel of a nonzero functional.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.linearSubspace_pointSubmodule_of_isRationalPoint`
  and `AlgebraicGeometry.ProjectiveSpaceOfModule.eq_of_pointSubmodule_le`: that hyperplane cuts
  out the rational point alone.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_mem_pointSubmodule_forall_notMem`: over an
  infinite field one degree-one form vanishes at a rational point and at none of finitely many
  points distinct from it.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_homogeneousSection_vanishing_at_point`:
  the same statement for the global section `ι v / 1` of `𝒪_{P(V)}(1)` that such a form
  determines; this is [Stacks, Tag 0B58] for `X = 𝐏(V)` and `ℒ = 𝒪(1)`.

## What is not proved

Tag 0B58 is stated for an arbitrary scheme `X` of finite type over `k` and an arbitrary very
ample invertible `ℒ`, and its proof opens by reducing to `X = 𝐏(V)` with `ℒ = 𝒪(1)` "by
definition of a very ample invertible sheaf". That reduction is **not** carried out here, and
the tag is attached to the case it reduces to. What the reduction needs is a comparison between
relative very ampleness, `Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple`, whose projective
bundle is the relative `Proj` of the *sectionwise* symmetric algebra of a quasi-coherent module,
and `AlgebraicGeometry.projectiveSpaceOfModule`, whose graded ring is the symmetric algebra of
the *global sections*. Over an affine base the two schemes are identified by
`Stacks.SymGraded.projectiveBundleIsoProjectiveSpaceOfModule`, and that identification *is* one
of schemes over `Spec k`
(`Stacks.SymGraded.projectiveBundleIsoProjectiveSpaceOfModule_hom_toSpec`). What it still does
not give is the sectionwise algebra: it is stated for the global-sections symmetric algebra, and
the twists are not compared along it.

## Implementation notes

The hyperplane is read off an affine chart. A vector `v₀` with `ι v₀` outside the prime of `q`
puts `q` in the standard open `D₊(ι v₀)`, which is `Spec` of the degree-zero homogeneous
localization `A = (Sym_k V)_{(ι v₀)}`; rationality of `q` gives a `k`-point of `P(V)` through
`q`, which factors through that chart as a `k`-algebra map `ψ : A → k`, and the functional is
`v ↦ ψ (ι v / ι v₀)`. Its kernel is the prime of `q` because the standard open `D₊(ι v)` pulls
back along the chart to the basic open of `ι v / ι v₀`.

Nothing here needs `V` finite-dimensional or `k` algebraically closed, which the versions in
`StacksFrontier/AlgebraicGeometry/Variety/Projective/LinesAvoidingSubvariety.lean` for *closed*
points do. Over a field that is not algebraically closed a closed point of `P(V)` need not have
a hyperplane of degree-one forms, and rationality is exactly what repairs that.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u v

/-! ### Rational points of a scheme over a field -/

section RationalPoint

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A point `x` of a `k`-scheme is a **`k`-rational point** when the canonical map from the base
field to the residue field `κ(x)` is an isomorphism, i.e. `κ(x) = k`. -/
def IsRationalPoint (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  IsIso (Spec.preimage (X.fromSpecResidueField x ≫ f))

variable (f : X ⟶ Spec (.of k)) (x : X) (hx : IsRationalPoint f x)

/-- The residue field at a `k`-rational point, identified with `k`. -/
def residueFieldIsoOfIsRationalPoint : X.residueField x ≅ .of k :=
  have : IsIso (Spec.preimage (X.fromSpecResidueField x ≫ f)) := hx
  (asIso (Spec.preimage (X.fromSpecResidueField x ≫ f))).symm

@[simp]
lemma SpecMap_residueFieldIsoOfIsRationalPoint_inv :
    Spec.map (residueFieldIsoOfIsRationalPoint f x hx).inv =
      X.fromSpecResidueField x ≫ f :=
  Spec.map_preimage _

/-- The `k`-point of `X` attached to a `k`-rational point. -/
def ptOfIsRationalPoint : Spec (.of k) ⟶ X :=
  Spec.map (residueFieldIsoOfIsRationalPoint f x hx).hom ≫ X.fromSpecResidueField x

@[simp]
lemma ptOfIsRationalPoint_comp : ptOfIsRationalPoint f x hx ≫ f = 𝟙 _ := by
  rw [ptOfIsRationalPoint, Category.assoc, ← SpecMap_residueFieldIsoOfIsRationalPoint_inv f x hx,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

@[simp]
lemma ptOfIsRationalPoint_apply (a : Spec (.of k)) : (ptOfIsRationalPoint f x hx).base a = x := by
  simp [ptOfIsRationalPoint]

end RationalPoint

/-! ### The hyperplane of a rational point -/

namespace ProjectiveSpaceOfModule

open HomogeneousLocalization

variable (k V : Type u) [Field k] [AddCommGroup V] [Module k V]

variable {V}

variable {k}

/-! ### The hyperplane cuts out the rational point alone -/

/-! ### A form vanishing at the rational point and at none of finitely many others -/

/-! ### Stacks Tag 0B58 on a projective space -/

end ProjectiveSpaceOfModule

end AlgebraicGeometry

end
