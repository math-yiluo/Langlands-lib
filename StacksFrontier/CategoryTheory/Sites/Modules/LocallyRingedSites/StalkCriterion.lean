module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Problem Description

Stacks Project Lemma 18.40.8, Tag 04H9.

We work with ringed topoi arising from sites. Fix a morphism of ringed topoi
`(f, f^#) : (Sh(C), O_C) -> (Sh(D), O_D)`, where `C`, `D` are sites, `Sh(C)`, `Sh(D)`
are their topoi of sheaves of sets, and `O_C`, `O_D` are sheaves of commutative
(unital) rings on `C`, `D` respectively.

For a sheaf of rings `O` the units sheaf `O^*` is the subsheaf of units: the
sheafification of the presheaf `U |-> O(U)^*`. For a point `p` the stalk `O_p` is a
ring with `(O^*)_p = (O_p)^*` (because `p^{-1}` is exact, hence preserves the
cartesian square defining the units). The composite point `q = f . p` and the map
`f^#` induce a ring homomorphism on stalks `phi_p : O_{D,q} -> O_{C,p}`.

The theorem asserts relations between:
* (1) a cartesian square of sheaves of sets on `C` relating the units sheaves and
      ring sheaves pulled back along `f`;
* (2) for every point `p` of `C`, a cartesian square of sets relating the
      unit-stalks and ring-stalks via `phi_p`;
* (3) (locally ringed case) for every point `p`, the stalk map `phi_p` is a local
      ring map;
together with the role of "enough points" / conservative families.

The published proof reads in full: "This lemma proves itself, in other words, it
follows by unwinding the definitions."

All rings are commutative with identity. We do not assume `D` has enough points
anywhere; only hypotheses on `C` (enough points / a conservative family) and on the
locally-ringed character of the two topoi are used.

## Design notes (faithfulness)

The canonical objects and maps attached to a sheaf of rings `O` are:

* `unitsToType : CommRingCat ⥤ Type` sends `R` to `Rˣ` (its underlying set), built
  from the genuine group-of-units functor `MonCat.units`; `unitsIncl` is the
  canonical inclusion `Rˣ -> R`.
* `unitsSheafFunctor` sends a sheaf of rings `O` to its units sheaf `O^*`, defined as
  the *sheafification* of the presheaf of units `U |-> O(U)ˣ`. Functorial in `O`, so
  the maps in condition (1) are induced canonically by `f^#`.
* `OsetFunctor` sends a sheaf of rings to its underlying sheaf of sets.
* `unitsInclSheaf` is the canonical inclusion of sheaves `O^* -> O_set`, the
  sheafification of `unitsIncl`.

The canonical identifications

* `(O^*)_p = (O_p)^*`  (the stalk of the units sheaf is the unit group of the stalk
  ring, Stacks Lemma 18.40.11 / exactness of `p^{-1}`), and
* `f^{-1}(O_D^*) = (f^{-1}O_D)^*`  (the inverse image of the units sheaf is the units
  sheaf of the inverse image, Stacks Lemma 18.40.11 / exactness of `f^{-1}`),

are part of the *data* of a `Point` and a `RingedToposHom` respectively (carried as
named natural isomorphisms `stalkUnitsIso`, `finvUnitsIso`), together with
*compatibility axioms* requiring them to commute with the canonical unit inclusions.
This pins them down as the canonical identifications and lets the literal squares in
conditions (1) and (2) be stated with the top-left objects `f^{-1}(O_D^*)` and
`(O_D^*)_q = stalk_q(O_D^*)` exactly as in the source.

The locally ringed condition (Definition 7) is formalized intrinsically: condition (1)
of Definition 7 is the sections-level statement "on every object `U` that is not
sheaf-theoretically empty (the empty sieve does not cover `U`), the sections `0` and
`1` of `O(U)` are distinct"; condition (2) is the local "unit or co-unit" condition.
The standard consequence that each stalk of a locally ringed topos is a local ring is
recorded by the field `isLocalRing_stalk`, which (per Stacks 18.40) holds at every
individual point under the locally ringed hypothesis alone, with no enough-points
assumption.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.Sheaves.LocallyRingedTopos

/-! ## The canonical units functor on commutative rings.

`unitsToType` is the functor `CommRingCat ⥤ Type` sending a ring `R` to its set of
units `Rˣ`, built from the genuine group-of-units functor `MonCat.units`.
`unitsIncl` is the canonical natural inclusion `Rˣ ↪ R`. -/

/-! ## Ringed topos over a site (Definition 1, object part).

A ringed topos is a site `(C, J)` together with a sheaf of commutative (unital)
rings `O`. Its topos of sheaves of sets is `Sheaf J (Type u)`. -/

/-- A ringed topos: a site `(C, J)` together with a sheaf of commutative rings. -/
structure RingedTopos where
  /-- the underlying category of the site -/
  C : Type u
  [cat : Category.{u} C]
  /-- the Grothendieck topology -/
  J : GrothendieckTopology C
  /-- the structure sheaf of rings -/
  O : Sheaf J CommRingCat.{u}

attribute [instance] RingedTopos.cat

namespace RingedTopos

variable (X : RingedTopos.{u})

end RingedTopos

/-! ## Morphisms of ringed topoi -/

namespace RingedToposHom

variable {X Y : RingedTopos.{u}}

end RingedToposHom

/-! ## Condition (1) -/

/-! ## Points and stalks -/

namespace Point

variable {X : RingedTopos.{u}}

end Point

/-! ## The induced ring map on stalks -/

/-! ## Algebraic core (Definitions 2, 5, 8 at the level of sets).

For a ring homomorphism `phi : R -> S`, the square of unit inclusions
```
  Rˣ  --Units.map phi-->  Sˣ
  | (.)                    | (.)
  v                        v
  R   --------phi------->   S
```
is cartesian in `Sets` iff `phi` reflects units, i.e. `∀ a, IsUnit (phi a) ↔ IsUnit a`.
For local rings this is the local-ring-map condition (`IsLocalHom`). -/

/-! ## Conditions (2) and (3) -/

/-! ## Conservative families and enough points (Definition 6). -/

/-! ## Locally ringed topoi (Definition 7).

A ringed site `(C, O)` is a *locally ringed site* (Stacks Definition 18.40.4) if:
1. the canonical map `∅^# → Equalizer(0, 1 : * → O)` is an isomorphism; equivalently,
   whenever `U` is not sheaf-theoretically empty, the sections `0, 1 ∈ O(U)` are
   distinct. We formalize this equivalent sections-level form: an object `U` is
   *sheaf-theoretically empty* exactly when the empty sieve `⊥` is a covering of `U`
   (`(⊥ : Sieve U) ∈ J U`), so condition (1) reads: for every `U` with
   `(⊥ : Sieve U) ∉ J U`, one has `(0 : O(U)) ≠ 1`.
2. for every object `U` and every `f ∈ O(U)` there is a covering `{U_j -> U}` such
   that for each `j` either `f|_{U_j}` or `(1 - f)|_{U_j}` is invertible.

This is intrinsic to the ringed site (point-independent).

A standard consequence (Stacks Lemma 18.40, used in parts 3 and 4) is that for *every*
point `p` the stalk `O_{C,p}` is a local ring. Crucially this holds at each individual
point under the locally ringed hypothesis alone, with **no enough-points assumption**:
the local "unit or co-unit" condition is preserved by the exact stalk functor. We
therefore record it as a field `isLocalRing_stalk` of the structure, so that the
locally-ringed parts of the theorem need no `HasEnoughPoints` hypothesis. -/

/-! ## Main Statements

The theorem (Stacks Tag 04H9, Lemma 18.40.8) consists of the implications below. -/

variable {X Y : RingedTopos.{u}}

end Stacks.Sheaves.LocallyRingedTopos
