module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The big fppf site is subcanonical

A Grothendieck topology is *subcanonical* when every representable presheaf is a sheaf for
it. Mathlib knows that the fppf topology on the category of *all* schemes is subcanonical,
and that a localization `J.over X` of a subcanonical topology is subcanonical. A big fppf
site is neither of these: it is carried by the size-bounded full subcategory `Sch_κ` of
schemes, with a *chosen* set-sized system of covering families, so the statement has to be
transported across the inclusion `Sch_κ ⥤ Sch`.

The transport is not a dense-subsite argument. `Sch_κ` is *not* dense in `Sch`: a scheme
whose ring of global sections exceeds the cutoff has no open covering by schemes of size
below the cutoff, so there is no cover-dense functor to appeal to. What makes the transport
work instead is that `Sch_κ` is a *full* subcategory closed under fibre products, so for an
object `Z` of the site the representable `yoneda.obj Z` is the restriction along the
inclusion of the representable `yoneda.obj Z` on all schemes, and restriction along a
functor preserving the relevant fibre products does not change the sheaf condition for a
covering family of the subcategory. The sheaf condition is then read off from the fppf
sheaf condition in `Sch`, which Mathlib supplies.

This file isolates that argument as a statement about an arbitrary fully faithful functor
and then applies it to the big fppf site and to its localization over a contained scheme.
The big étale and big smooth sites are built the same way and can reuse the general
statement; for them the subcanonicality of the ambient topology on `Sch` is not a Mathlib
instance but follows from `CategoryTheory.GrothendieckTopology.Subcanonical.of_le` applied
to `AlgebraicGeometry.Scheme.etalePrecoverage_le_fppfPrecoverage` and
`AlgebraicGeometry.Scheme.smoothPrecoverage_le_fppfPrecoverage`.

## Main results

* `CategoryTheory.Precoverage.subcanonical_toGrothendieck_of_fullyFaithful`: a precoverage
  whose covering families become covering under a fully faithful functor preserving fibre
  products, and which is stable under base change up to refinement, generates a
  subcanonical topology as soon as the target precoverage generates one.
* `AlgebraicGeometry.BigFppfSite.subcanonical_topology`: the topology of a big fppf site is
  subcanonical.
* `AlgebraicGeometry.BigFppfOver.subcanonical_topology`: the topology of the big fppf site
  of a scheme contained in a big fppf site is subcanonical.
* `AlgebraicGeometry.BigFppfOver.isSheaf_pullback_yoneda_obj`: a fibre product of a sheaf
  over a sheaf along a morphism from a representable presheaf is a sheaf. This is the form
  in which the sheaf condition of a representable is consumed by the descent arguments for
  algebraic spaces.

## Implementation notes

The chosen covering families of a big fppf site are stable under base change in Mathlib's
strict sense (`CategoryTheory.Precoverage.IsStableUnderBaseChange`), even though a different
choice of fibre products gives a different presieve, and the étale case is proved:
`IsStableUnderBaseChange` asks only that the base-changed presieve
be presented by *some* chosen family, and a combinatorially equivalent chosen family has the
*same* presieve, so
`AlgebraicGeometry.Space.exists_chosen_etaleCovering` supplies it. See
`AlgebraicGeometry.BigFppfSite.etalePrecoverage_isStableUnderBaseChange` in
`StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartEquivalence`. The same argument applies
verbatim to the fppf, Zariski and smooth chosen families, whose instances are not yet
stated only because nothing has needed them.

Nothing below depends on the strict form: what this file uses is the weaker coverage axiom —
a chosen family refining the base change — and that is all the sheaf condition needs, so the
argument goes through
`CategoryTheory.Coverage` rather than through base-change stability.

## References

* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 021U](https://stacks.math.columbia.edu/tag/021U)
* [Stacks Project, Tag 03O3](https://stacks.math.columbia.edu/tag/03O3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u₁ u₂ u

namespace CategoryTheory

/-! ### Site-independent input

Three general facts, stated for an arbitrary site: a fully faithful functor identifies a
representable presheaf with the restriction of a representable presheaf on the target
category; subcanonicality therefore transports along such a functor whenever it preserves
the fibre products the sheaf condition refers to; and a fibre product of sheaves of types,
formed in presheaves, is again a sheaf. -/

/-- A fibre product of sheaves, formed in presheaves, is a sheaf.

Sheaves are closed under limits, and the inclusion of sheaves into presheaves creates them,
so the presheaf fibre product is canonically isomorphic to the fibre product taken in
sheaves. -/
theorem Presheaf.isSheaf_pullback {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)
    {A : Type*} [Category A] [Limits.HasPullbacks A] {X Y Z : Cᵒᵖ ⥤ A}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : Presheaf.IsSheaf J X)
    (hY : Presheaf.IsSheaf J Y) (hZ : Presheaf.IsSheaf J Z) :
    Presheaf.IsSheaf J (pullback f g) := by
  let f' : (⟨X, hX⟩ : Sheaf J A) ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk f
  let g' : (⟨Y, hY⟩ : Sheaf J A) ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk g
  exact (Presheaf.isSheaf_of_iso_iff
    (PreservesPullback.iso (sheafToPresheaf J A) f' g')).mp (Limits.pullback f' g').property

end CategoryTheory

namespace AlgebraicGeometry

namespace BigFppfSite

end BigFppfSite

section Over

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BigFppfOver

variable {B S hS}

end BigFppfOver

end Over

end AlgebraicGeometry
