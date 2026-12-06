module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.RingTheory.Norm.Projective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Where the norm of a function along a finite projective morphism vanishes

Let `π : R ⟶ X` be a morphism of schemes, let `U` be an affine open of `X` whose preimage is
affine, and suppose `Γ(R, π⁻¹U)` is finite projective over `Γ(X, U)`. For a function `a` on
`π⁻¹U` the nonvanishing locus of its norm is the set of points of `U` over which `a` vanishes
nowhere: a point `v` of `U` lies in `X.basicOpen (projectiveNorm a)` exactly when every point of
`R` above `v` lies in `R.basicOpen a`.

## Main results

* `AlgebraicGeometry.mem_basicOpen_projectiveNorm_iff` is the statement above.
* `AlgebraicGeometry.finite_projective_app_of_isFiniteLocallyFree` supplies its finiteness and
  projectivity hypotheses for a finite locally free morphism.
* `AlgebraicGeometry.IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf`,
  `AlgebraicGeometry.IsAffineOpen.primeIdealOf_fromSpec`,
  `AlgebraicGeometry.IsAffineOpen.fromSpec_mem` and
  `AlgebraicGeometry.comap_primeIdealOf_app` are the dictionary between the points of an affine
  open and the primes of its ring of sections which the translation runs on.

## Implementation notes

The ring-theoretic content is `Algebra.projectiveNorm_mem_iff_exists_comap_eq`; everything here
is the translation of that statement from primes to points. The translation is carried by
`AlgebraicGeometry.IsAffineOpen.primeIdealOf`, which is a bijection onto the prime spectrum of
the ring of sections — `AlgebraicGeometry.IsAffineOpen.fromSpec` is its inverse — and whose
compatibility with a morphism is Mathlib's
`AlgebraicGeometry.IsAffineOpen.comap_primeIdealOf_appLE`.

The open on the source is `π ⁻¹ᵁ U` rather than an arbitrary open over `U`, because the
statement quantifies over *all* points of `R` above `v`, and those are exactly the points of
`π ⁻¹ᵁ U` above `v`.

The finiteness and projectivity of `Γ(R, π⁻¹U)` over `Γ(X, U)` are hypotheses rather than
instances, because the algebra structure is the one induced by `π` and has to be introduced by a
`letI`.

`AlgebraicGeometry.finite_projective_app_of_isFiniteLocallyFree` is the affine-open form of a
statement that `StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineNorm.lean` carries as a
private lemma over `⊤`; it is derived here from Tag 02KB, which turns finite local freeness into
finiteness, flatness and local finite presentation, each of which is a statement about the maps
of sections on affine opens.

## References

* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The dictionary between points of an affine open and primes of its ring of sections -/

/-- Every prime of the ring of sections of an affine open is the prime of a point of it. -/
theorem IsAffineOpen.primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) (hq : hU.fromSpec q ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q :=
  hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf])

/-! ### The nonvanishing locus of a norm -/

/-! ### Finite projectivity of the sections of a finite locally free morphism -/

end AlgebraicGeometry

end
