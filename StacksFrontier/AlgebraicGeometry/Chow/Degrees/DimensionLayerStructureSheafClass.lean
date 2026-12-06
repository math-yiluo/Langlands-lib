module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealFiltration.NoetherianInduction
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The class of a coherent module in a dimension layer is the class of a sum of structure sheaves

Let `(S, δ)` be a base situation with a dimension function, let `X` be a scheme locally of finite
type over `S`, and let `k ∈ ℤ`. Tag 02S9 asserts that the two homomorphisms

`Z_k(X) ⟶ K₀(Coh_{≤k}(X)/Coh_{≤k-1}(X))` and `K₀(Coh_{≤k}(X)/Coh_{≤k-1}(X)) ⟶ Z_k(X)`

are mutually inverse. One composite is the identity unconditionally
(`Stacks.Chow.dimensionLayerCycleHom_comp_cycleDimensionLayerHom`); the remaining content is that
for a coherent module `F` of support dimension at most `k` the class of `F` in the layer is the
class of the locally finite direct sum `⨁_ξ 𝒪_{Z_ξ}^{⊕ m_ξ}` attached to the cycle
`[F]_k = ∑ m_ξ [Z_ξ]`. That assertion is
`Stacks.Chow.DimensionLayerClassIsStructureSheafSum`, and it is proved here for a Noetherian
scheme.

It is an assertion about *classes in the Grothendieck group*, not about objects. The stronger
assertion `Stacks.Chow.DimensionLayerIsStructureSheafSum`, that `F` and that direct sum become
isomorphic in the layer, is false: on `X = Spec k[t]` over `S = Spec k` with `δ = dim` and `k = 0`
every nonzero coherent module has support of delta-dimension `0`, so `Coh_{≤-1}(X) = 0` and the
localization functor onto the layer is an equivalence; for `F = 𝒪_X/(t²)` the cycle is `2[(t)]`
and the direct sum is `(𝒪_X/(t))^{⊕2}`, and a module of length two over a discrete valuation ring
is not the square of the residue field. The two classes in `K₀` agree all the same, which is all
the two homomorphisms of Tag 02S9 see.

## Main definitions

* `Stacks.Chow.DimensionLayerClassIsStructureSheafSum` — the assertion that in
  `K₀(Coh_{≤k}(X)/Coh_{≤k-1}(X))` the class of a coherent module of support dimension at most `k`
  is the class of the locally finite direct sum of the structure sheaves of the integral closed
  subschemes of its cycle, taken with multiplicity.
* `Stacks.Chow.DimensionLayerClassMemRange` — the assertion, for a single `𝒪_X`-module, that its
  class in the layer lies in the image of the map `Z_k(X) ⟶ K₀(Coh_{≤k}/Coh_{≤k-1})`.
* `Stacks.Chow.dimLEObj` — a coherent `𝒪_X`-module all of whose support points have relative
  dimension at most `k`, read as an object of `Coh_{≤k}(X)`.
* `Stacks.Chow.cycleDimensionLayerEquiv` — for a Noetherian scheme, the group of `k`-cycles and
  the Grothendieck group of the dimension layer, identified.
* `Stacks.Chow.singlePointCoeff` and `Stacks.Chow.pointCoefficients` — the coefficient function of
  the prime cycle `[closure {ξ}]`.
* `Stacks.Chow.pushforwardUnitIsoIntegralComponent` — the structure sheaf of an integral closed
  subscheme is the structure sheaf of the integral closed subscheme attached to its generic point.

## Main results

* `Stacks.Chow.cycleDimensionLayerHom_dimensionLayerCycle_of_mem_range` — **membership in the
  image is already the inverse identity at `F`**: if the class of `F` in the layer is the image of
  *some* `k`-cycle, that cycle is forced to be `[F]_k`, because the cycle class homomorphism is a
  left inverse of the map from cycles. No multiplicity computation is involved.
* `Stacks.Chow.of_add_of_shortExact`, `Stacks.Chow.of_eq_zero_of_lowerDimensionClass` — the two
  facts that make that membership a dévissage statement: the classes in the layer are additive
  along a short exact sequence of `Coh_{≤k}(X)`, read on the underlying `𝒪_X`-modules, and the
  class of a module of support dimension at most `k - 1` vanishes.
* `Stacks.Chow.dimensionLayerClassMemRange_pushforward_integralIdeal` — the case of the direct
  image `i_*I` of a quasi-coherent sheaf of ideals on an integral closed subscheme `i : Z ⟶ X`.
  Writing `ξ` for the image of the generic point of `Z`: if `ξ` has relative dimension less than
  `k` the whole module lies in `Coh_{≤k-1}(X)` and its class vanishes; otherwise `i_*I ⊆ i_*𝒪_Z`
  has a quotient whose support misses `ξ`, because the stalk of `i_*𝒪_Z` at `ξ` has length one
  while that of `i_*I` is nonzero, so the two classes agree, and `i_*𝒪_Z` is the structure sheaf
  of the integral closed subscheme attached to `ξ`.
* `Stacks.Chow.dimensionLayerClassMemRange_of_isCoherent` — on a Noetherian scheme every coherent
  module has such a class, by the dévissage filtration of Stacks 01YF and the induction of
  Stacks 01YG. Over a scheme merely locally of finite type over the base the same conclusion is
  `Stacks.Chow.dimensionLayerClassMemRange_of_stalkKilled`, for a module killed at every
  top-dimensional point of its support; see "What is not proved".
* `Stacks.Chow.dimensionLayerClassIsStructureSheafSum_of_isNoetherian` — hence the assertion
  itself, for a Noetherian scheme.
* `Stacks.Chow.cycleDimensionLayerHom_dimensionLayerCycle`,
  `Stacks.Chow.cycleDimensionLayerHom_comp_dimensionLayerCycleHom`,
  `Stacks.Chow.surjective_cycleDimensionLayerHom`,
  `Stacks.Chow.bijective_cycleDimensionLayerHom` — **the remaining inverse identity of Tag 02S9
  for a Noetherian scheme**, and the bijectivity of the two maps that follows.
* `Stacks.Chow.classIsStructureSheafSum_of_isStructureSheafSum` — the false object-level assertion
  implies the class-level one, so everything deduced from the latter is also a consequence of the
  former.

## Implementation notes

An object of `Coh_{≤k}(X)` is determined by its underlying `𝒪_X`-module, the coherence and the
dimension bound being propositions; `Stacks.Chow.dimLE_ext` records that, so a statement about
objects of the layer can be made into a statement about `𝒪_X`-modules, which is the shape the
dévissage engine of Stacks 01YG consumes.

The dimension bound on an object of `Coh_{≤k}(X)` is equivalent to the pointwise bound
`relativeDimension ≤ k` on the support, by
`Stacks.Chow.schemeDeltaDimension_reducedSupport_le_iff`, and in that form it is inherited by sub-
and quotient modules from the containment of supports. The bound itself is read off as
`(Stacks.Chow.dimLEObj C f k M hc h).property`, which carries the coherence witness it was built
from and therefore needs no instance to be found again.

Short exactness is transported between `Coh_{≤k}(X)` and all `𝒪_X`-modules along the two
inclusions, which are fully faithful: forwards by exactness of the inclusion of a Serre
subcategory, backwards by `CategoryTheory.ShortExact.reflects_shortExact_of_faithful`.

The comparison of `i_*𝒪_Z` with the structure sheaf of the integral closed subscheme attached to
`ξ` goes through the ideal sheaves: `Scheme.Hom.ker i` has support the closure of `ξ`, and its
subscheme is reduced because it is isomorphic to the integral scheme `Z`, so
`Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme` identifies it with
`Stacks.Chow.integralComponentAt ξ`; the two closed immersions with equal ideal sheaf differ by an
isomorphism, along which the structure sheaf is carried to the structure sheaf.

## What is not proved

`Stacks.Chow.DimensionLayerClassIsStructureSheafSum` is proved here only for a Noetherian
scheme, and the five declarations of this file that register Tag 02S9 carry `[IsNoetherian X]`
accordingly: that is an *added hypothesis*, since the tag asks only that `X` be locally of finite
type over the base. Over such a scheme the filtration of Stacks 01YF is unavailable, and the
source argues instead with the locally finite direct sum `⨁_{p ≥ 0} F^p` of the terms of a
filtration spread out from the stalks at the generic points of the support.

**All but one step of that argument is proved, with no Noetherian hypothesis.**

* `Stacks.Chow.of_eq_natCoproduct_cokernel_of_filtration`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerTelescope`, is the telescope: for a
  decreasing sequence of coherent modules with locally finite supports of delta-dimension at most
  `k`, the class of the zeroth term is the class of the direct sum of the successive quotients.
* `Stacks.Chow.of_eq_natCoproduct_adicGraded`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerAdicFiltration`, feeds the ideal-adic
  filtration `F ⊇ J·F ⊇ J²·F ⊇ …` of the ideal sheaf `J` of the support into it and concludes
  `[F] = [⨁_{p ≥ 0} J^p·F / J^{p+1}·F]`.
* `Stacks.Chow.exists_free_comparison_near_genericPoint`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.GenericFreeComparison`, is **Stacks 01YE over a
  locally Noetherian scheme**: the source's choice of a power of an ideal sheaf needs one
  exponent valid over the whole of `Z`, hence `Z` quasi-compact, and is replaced by Stacks 0FD0,
  which holds over a locally Noetherian scheme. The two comparison maps it produces are not
  claimed to be monomorphisms, which the dévissage of a layer does not need.
* `Stacks.Chow.dimensionLayerClassMemRange_of_stalkKilled`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerGenericDevissage`, is the dévissage
  itself: **a coherent module whose stalk at every point of delta-dimension `k` in its support is
  annihilated by the maximal ideal there has its class in the image of `Z_k(X) → K₀`**, over a
  scheme merely locally of finite type over the base. The locally finite direct sums of the
  comparison modules and of the structure sheaves are assembled, and the two induced morphisms
  are invertible near every point of delta-dimension `k` because near such a point only one
  summand survives (`Stacks.Chow.exists_isIso_restrict_sigmaι`); their kernels and cokernels
  therefore lie in `Coh_{≤k-1}(X)`.

**What is left is one implication.** The graded pieces of the ideal-adic filtration are annihilated
by `J`, with no quasi-compactness (`smul_top_cokernel_idealPowStep_of_isLocallyNoetherian` in
`Stacks.AlgebraicGeometry.IrreducibleDevissage`), so their direct sum is annihilated by `J` as
well. Turning that into the hypothesis of `Stacks.Chow.dimensionLayerClassMemRange_of_stalkKilled`
needs the stalk of `J` at a point `ξ` of delta-dimension `k` of `supp F` to be the *whole* maximal
ideal of `𝒪_{X, ξ}` — equivalently that the local ring at `ξ` of the reduced induced structure on
`supp F` is a field, which it is, `ξ` being the generic point of an irreducible component of a
reduced scheme. The field statement itself is available as
`AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents`; what is absent is the
identification of the stalk of the ideal sheaf of a closed subscheme with the kernel of the stalk
map of its closed immersion, which is what carries a section-level annihilation to a germ-level
one. For that reason the five declarations below carry the Noetherian hypothesis.

## References

* [Stacks Project, Tag 02S9](https://stacks.math.columbia.edu/tag/02S9)
* [Stacks Project, Tag 02MU](https://stacks.math.columbia.edu/tag/02MU)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
* [Stacks Project, Tag 02S8](https://stacks.math.columbia.edu/tag/02S8)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### Two facts about zero objects and cokernels -/

/-! ### Supports along monomorphisms and epimorphisms -/

variable {X : Scheme.{u}}

/-! ### The structure sheaf of an integral closed subscheme -/

/-! ### Relative dimension along a specialization -/

variable (C : ChowSituation.{u}) (f : X ⟶ C.S) [LocallyOfFiniteType f]

/-- **Stacks 02JW.** The relative dimension drops strictly along a nontrivial specialization, it
being the underlying function of a dimension function on `X`. -/
theorem relativeDimension_lt_of_mem_closure_of_ne {x y : X} (hmem : y ∈ closure {x})
    (hne : y ≠ x) :
    relativeDimension C.dimensionFunction f y < relativeDimension C.dimensionFunction f x := by
  obtain ⟨d, hd⟩ := relativeDimension_isDimensionFunction C.isUniversallyCatenary
    C.dimensionFunction f
  have hlt := d.strictAnti_specializes ((isGenericPoint_closure (x := x)).specializes hmem)
    (Ne.symm hne)
  rw [hd, hd] at hlt
  exact hlt

/-! ### Objects of a dimension layer -/

variable (k : ℤ)

/-! ### Classes in the Grothendieck group of a dimension layer -/

/-! ### The coefficient function of a prime cycle -/

section SinglePointCoeff

variable {Y : Type*}

end SinglePointCoeff

/-! ### The remaining step of Tag 02S9, at the level of classes -/

/-! ### The dévissage -/

/-! ### The consequences of Tag 02S9 -/

end Stacks.Chow

end
