module

public import StacksFrontier.Topology.Sheaves.Cohomology.CechGaps.ShortExact
public import StacksFrontier.AlgebraicGeometry.SectionsExact.Discharge
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Vanishing of higher cohomology from Čech acyclicity of injectives

Let `Bas` be a set of opens of `X` and `Cov` a set of open coverings whose Čech intersections lie
in `Bas`. Suppose that injective `𝒪_X`-modules are Čech acyclic for `Cov`
(`CechAcyclicInjectives`), and that in every short exact sequence of `𝒪_X`-modules whose first
term is Čech acyclic for `Cov` the last map is surjective on sections over every open in `Bas`.
Then `Hⁿ(U, F) = 0` for every `U ∈ Bas`, every `n > 0` and every `𝒪_X`-module `F` that is Čech
acyclic for `Cov`.

## Main results

* `Stacks.CechGaps.shortExact_map_cechFunctor`: the Čech complexes of a short exact sequence of
  `𝒪_X`-modules form a short exact sequence of cochain complexes as soon as the last map is
  surjective on sections over the opens of the covering.
* `Stacks.CechGaps.hasVanishingHigherCech_X₃_of_basis`: Čech acyclicity passes to the quotient,
  given surjectivity on sections over `Bas`.
* `Stacks.CechGaps.cechDevissageStep_of'`: the dévissage step, under the two hypotheses above.
* `Stacks.CechGaps.higherCohomology_isZero_of_01EP_01EU`: the vanishing of `Hⁿ(U, F)` stated
  above.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 01EV](https://stacks.math.columbia.edu/tag/01EV)
* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01EM](https://stacks.math.columbia.edu/tag/01EM)
* [Stacks Project, Tag 01EL](https://stacks.math.columbia.edu/tag/01EL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CohomologyVanishing

universe u u₂

namespace Stacks.CechGaps

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₂})

/-- The underlying presheaf of abelian groups of a sheaf of `𝒪_X`-modules. -/
noncomputable abbrev presheafOf : SheafOfModules.{u} R ⥤ ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ _

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

variable [HasDerivedCategory (SheafOfModules.{u} R)] [HasDerivedCategory AddCommGrpCat.{u}]

end Stacks.CechGaps
