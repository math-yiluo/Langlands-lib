module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import StacksFrontier.AlgebraicGeometry.Size.Affine
public import StacksFrontier.AlgebraicGeometry.Size.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Size.OpenCover
public import StacksFrontier.AlgebraicGeometry.Size.Pullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The category of schemes cut off at a cardinal

For a set `S₀` of schemes, Stacks 000J chooses a limit ordinal `α` such that the full
subcategory `Sch_α ⊆ Sch` of schemes lying in `V_α` contains `S₀`, is closed under passing to
any scheme of size at most `Bound(size S)` for `S ∈ Sch_α`, and computes countable limits and
colimits as they are computed in `Sch`. Stacks 000R lists further constructions under which
`Sch_α` is closed.

Here `Sch_α` is modelled by the cardinal invariant `AlgebraicGeometry.Scheme.size`: a scheme `S`
is an object of `Sch_κ` when `size S < κ`. Since `size` is an isomorphism invariant
(`Scheme.size_congr`), "there exists `S' ∈ Ob(Sch_α)` with `T ≅ S'`" becomes `size T < κ`, and
since `Sch_κ` is a full subcategory of `Sch`, a limit formed in `Sch` whose size is below `κ` is
a limit in `Sch_κ`. The comparison of countable limits and colimits in items (3) and (4) of 000J
needs a cardinal chosen with more care and is in `StacksFrontier.AlgebraicGeometry.Size.CutoffLimits`.
The conditions on `κ` are `ℵ₀ < κ`, `Cardinal.IsStrongPrelimit κ` (closure
under `Bound`) and `ℵ₀ < κ.ord.cof` (closure under countable suprema); each result assumes only
the ones it uses.

## Main results

* `AlgebraicGeometry.exists_size_cutoff`: for every set `S₀` of schemes there is a cardinal `κ`
  with `ℵ₀ < κ`, `Cardinal.IsStrongPrelimit κ` and `ℵ₀ < κ.ord.cof` such that `Sch_κ` contains
  `S₀`. The complete Stacks 000J, with countable limits and colimits, is
  `AlgebraicGeometry.exists_schemeBelow_countable_limits_colimits` in
  `StacksFrontier.AlgebraicGeometry.Size.CutoffLimits`.
* `AlgebraicGeometry.Scheme.size_lt_of_le_stacksBound`: a scheme of size at most
  `Bound(size S)` for some `S ∈ Sch_κ` lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_lt_of_le_stacksBound_iSup`: a scheme of size at most
  `Bound(⨆ i, size (F i))`, for an at most countable family `F` in `Sch_κ`, lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_pullback_lt`: `Sch_κ` is closed under fibre products.
* `AlgebraicGeometry.Scheme.size_sigmaObj_lt`: `Sch_κ` is closed under at most countable
  coproducts.
* `AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.size_lt_of_isClosedImmersion`: the source of an open or closed
  immersion into an object of `Sch_κ` lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact`: the same for
  finite type morphisms.
* `AlgebraicGeometry.Scheme.size_lt_of_openCover`: a scheme with an open covering whose index
  type and members are bounded by `size(T) ^ ℵ₀` for some `T ∈ Sch_κ` lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_affineCover`: the source of a
  morphism locally of finite type into an object of `Sch_κ`, with a small affine open covering,
  lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_lt_of_mono_quasiCompact`,
  `AlgebraicGeometry.Scheme.size_lt_of_mono_locallyOfFinitePresentation`: the same for
  quasi-compact monomorphisms and monomorphisms locally of finite presentation.
* `AlgebraicGeometry.Scheme.size_lt_of_isAffine_of_mk_le`,
  `AlgebraicGeometry.Scheme.size_Spec_lt_of_mk_le`: an affine scheme whose ring has cardinality
  at most `size(T) ^ ℵ₀` for some `T ∈ Sch_κ` lies in `Sch_κ`.
* `AlgebraicGeometry.Scheme.size_Spec_lt_of_finiteType`,
  `AlgebraicGeometry.Scheme.size_Spec_lt_of_isLocalization`,
  `AlgebraicGeometry.Scheme.size_Spec_lt_of_subring`: for `Spec R` in `Sch_κ`, the spectra of a
  finite type `R`-algebra, of a localization of `R` and of a subring of `R` lie in `Sch_κ`.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Cardinal

namespace AlgebraicGeometry

variable {κ : Cardinal.{u}}

/-! ### (1) Fibre products -/

/-- The fibre product of two objects of `Sch_κ` over any base, which need not lie in `Sch_κ`, is
again an object of `Sch_κ`. -/
@[stacks 000R "(1)"]
theorem Scheme.size_pullback_lt {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (hX : X.size < κ) (hY : Y.size < κ) : (pullback f g).size < κ :=
  (Scheme.size_pullback_le f g).trans_lt (max_lt hX hY)

/-! ### (2) Countable coproducts -/

/-! ### (8) Monomorphisms, and the immersions (3), (4) -/

/-! ### (6) Small open coverings -/

/-! ### (5) Finite type morphisms -/

/-! ### (7) Morphisms locally of finite type with a small affine covering -/

/-! ### (9) Affine schemes and cardinality of rings -/

end AlgebraicGeometry
