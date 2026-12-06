module

public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Zariski, étale, smooth and syntomic sites carried by a chosen big fppf site

Having chosen a big fppf site `Sch_fppf`, one does *not* repeat the construction of a
size-bounded category of schemes for the coarser topologies. The big Zariski, étale, smooth
and syntomic sites are declared to have the *same* underlying category `Sch_κ`, and their
covering families are the sub-collection of the chosen fppf covering families which happen
to be coverings for the respective topology.

This file records those four sub-collections, the precoverage each presents, and the
Grothendieck topology each generates.

## Main definitions

* `AlgebraicGeometry.BigFppfSite.zariskiCovering`,
  `AlgebraicGeometry.BigFppfSite.etaleCovering`,
  `AlgebraicGeometry.BigFppfSite.smoothCovering` and
  `AlgebraicGeometry.BigFppfSite.syntomicCovering` are the four sub-collections of the
  chosen fppf covering families of a big fppf site.
* `AlgebraicGeometry.BigFppfSite.chosenPrecoverage` presents an arbitrary collection of
  covering families of `Sch_κ` as a precoverage, and the four `*Precoverage`
  abbreviations apply it to the four sub-collections.
* `AlgebraicGeometry.BigFppfSite.zariskiTopology`,
  `AlgebraicGeometry.BigFppfSite.etaleTopology`,
  `AlgebraicGeometry.BigFppfSite.smoothTopology` and
  `AlgebraicGeometry.BigFppfSite.syntomicTopology` are the topologies they generate.

## Main results

* `AlgebraicGeometry.BigFppfSite.mem_chosenPrecoverage_iff`: membership in `chosenPrecoverage`
  is characterized by a presenting covering family.
* `AlgebraicGeometry.BigFppfSite.isFppfCovering_of_isZariskiCovering`: a Zariski covering family
  of `Sch_κ` is an fppf covering family.
* `AlgebraicGeometry.BigFppfSite.zariskiCovering_has_representative`: every Zariski covering
  family of `Sch_κ` is combinatorially equivalent to a chosen one.

## References

* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.BigFppfSite

variable (B : BigFppfSite.{u})

/-! ### The four sub-collections of the chosen fppf covering families -/

/-- The chosen étale covering families of `Sch_κ` are the chosen fppf covering families which are
étale coverings. -/
@[stacks 03FF "étale coverings"]
abbrev etaleCovering (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ IsEtaleCovering E

/-! ### The topologies they generate -/

/-! ### Representatives among the chosen Zariski covering families -/

/-! ### The projections of the four sub-collections -/

end AlgebraicGeometry.BigFppfSite
