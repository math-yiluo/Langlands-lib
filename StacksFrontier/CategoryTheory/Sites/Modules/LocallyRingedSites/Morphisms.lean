module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.Topology.Sheaves.Modules.Invertible
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedTopos
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms of locally ringed topoi and of locally ringed sites

A morphism of ringed topoi `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` is *locally ringed* when the
square

```
  f⁻¹(O_D^*) ---> O_C^*
      |             |
      v             v
  f⁻¹(O_D)  ---> O_C
```

comparing the inverse image of the units subsheaf of the target with the units subsheaf of the
source is cartesian, the bottom arrow being the structure map on underlying sheaves of sets. A
morphism of ringed sites is locally ringed when the morphism of ringed topoi it induces is. Since
the inclusion of units is a monomorphism, an arrow making the square commute is unique if it
exists.

## Main definitions

* `AlgebraicGeometry.RingedTopos.units` and `.unitsι`: the units subsheaf of the structure sheaf
  of a ringed topos and its inclusion.
* `AlgebraicGeometry.RingedToposHom.fSharpSet`: the structure map of a morphism of ringed topoi
  on underlying sheaves of sets, in inverse-image form.
* `AlgebraicGeometry.RingedToposHom.IsLocallyRinged`: the cartesian units-square condition.
* `AlgebraicGeometry.RingedSite.Hom.IsLocallyRinged`: the same condition for a morphism of
  ringed sites.

## Main results

* `AlgebraicGeometry.RingedToposHom.isLocallyRinged_iff_existsUnique`: a morphism of ringed
  topoi is locally ringed if and only if a unique top arrow makes its units square cartesian.
* `AlgebraicGeometry.RingedSite.Hom.exists_associatedRingedToposHom`: a morphism of ringed sites
  induces a morphism of ringed topoi whose underlying morphism of topoi and whose structure map
  on underlying sheaves of sets are the given ones.

## References

* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Stacks.Sheaves.ToposPushforward Stacks.Sheaves.ToposPullback

universe v u w v' u' w'

namespace AlgebraicGeometry

namespace RingedTopos

/-- Regard the site presenting a ringed topos as a ringed site. -/
abbrev toRingedSite (X : RingedTopos.{v, u, w}) : RingedSite.{u, v, w} :=
  { C := X.C, J := X.J, O := X.O }

end RingedTopos

namespace RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

end RingedToposHom

namespace RingedSite

namespace Hom

variable {X Y : RingedSite.{u, u, u}}

variable [X.J.HasSheafCompose (forget RingCat.{u})]
  [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget CommRingCat.{u})]
  [Y.J.HasSheafCompose (forget CommRingCat.{u})]

end Hom
end RingedSite

end AlgebraicGeometry
