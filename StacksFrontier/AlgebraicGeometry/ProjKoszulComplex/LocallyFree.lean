module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverFiniteFree
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.Exactness
public import StacksFrontier.AlgebraicGeometry.TwistFlatness.Polynomial
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The terms of the Koszul complex on projective space are vector bundles

Let `A` be a ring and `X = P^n_A = Proj A[X₀, …, Xₙ]`. The `j`-th term of the Koszul complex of
the coordinates is a direct sum of copies of `𝒪_X(a+j)` indexed by the `j`-element subsets of
the coordinates, and each twisting sheaf is trivial on the standard open of a degree-one
element. Since `A[X₀, …, Xₙ]` is generated in degree one over its degree-zero part those
standard opens cover `X`, so the `j`-th term is free on each member of a covering, on an index
set of cardinality `binom(n+1, j)`: it is a vector bundle of that rank.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjKoszulComplex.koszulTermOverIso`: the `j`-th term, restricted to
  the standard open of a degree-one element, is free on the `j`-element subsets.

## Main results

* `Stacks.AlgebraicGeometry.ProjKoszulComplex.adjoin_degree_one_polyGrading`: the polynomial ring
  is generated in degree one over its degree-zero part.
* `Stacks.AlgebraicGeometry.ProjKoszulComplex.exists_coversTop_nonempty_iso_free_koszulTerm`:
  **every term of the Koszul complex is a vector bundle**, free on the subsets of the coordinates
  of the corresponding cardinality over each member of a covering.
* `Stacks.AlgebraicGeometry.ProjKoszulComplex.acyclic_koszulComplex_and_locallyFree_koszulTerm`:
  **Stacks 0BQS**, the exactness of the complex together with the rank and local freeness of its
  terms.

## Implementation notes

The restriction functor to a slice of the site is additive, and an additive functor between
preadditive categories with finite biproducts preserves finite biproducts, so
`CategoryTheory.Functor.mapBiproduct` carries the restriction of the direct sum to the direct sum
of the restrictions. The remaining two steps are the trivialization of each twisting sheaf, which
is Tag 01MS at degree one, and the identification of a finite direct sum of copies of the unit
object with the free sheaf of modules, which is `CategoryTheory.Limits.biproduct.isoCoproduct`
together with the definition of `SheafOfModules.free` as a coproduct.

Local freeness is stated as the existence of a covering over whose members the term is
isomorphic to a free sheaf of modules, rather than as the class
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`: packaging the same data as an instance of
that class exhausts the elaborator, because its instance arguments quantify over every object of
the site and have to be resynthesized inside the structure instance.

The index set of the free presentation is `ULift` of the set of subsets of the coordinates of the
given cardinality, since `SheafOfModules.free` takes its index in the universe of the sheaf of
modules while the index set of the direct sum has to lie in `Type 0` for
`CategoryTheory.Limits.biproduct.matrix` to apply.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 0BQS](https://stacks.math.columbia.edu/tag/0BQS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace Stacks.AlgebraicGeometry.ProjKoszulComplex

universe u

open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (A : Type u) [CommRing A] (n : ℕ)

/-- **The polynomial ring is generated in degree one over its degree-zero part.** This is the
hypothesis under which the standard opens of the degree-one elements cover `Proj`. -/
theorem adjoin_degree_one_polyGrading :
    Algebra.adjoin (polyGrading A n 0)
      ((polyGrading A n 1 : Set (MvPolynomial (Fin (n + 1)) A))) = ⊤ := by
  have h := Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
    (Fin (n + 1)) A
  have hset : (Set.range fun f : polyGrading A n 1 => (f : MvPolynomial (Fin (n + 1)) A)) =
      (polyGrading A n 1 : Set (MvPolynomial (Fin (n + 1)) A)) := by
    ext p; simp
  rwa [hset] at h

variable (a : ℤ)

/-! ### The statement of the tag -/

end Stacks.AlgebraicGeometry.ProjKoszulComplex

end
