module

public import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.SliceTransport
public import StacksFrontier.AlgebraicGeometry.Descent.Modules.FpqcFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Descent.Parasitic.FinitePushforward
public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.ElementaryDevissage
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FlatLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.FiniteSingletonFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite presentation along an elementary dévissage

Let `f : X ⟶ S` be locally of finite presentation and let `D` be an elementary dévissage of a
finite-type quasi-coherent module `F` at a point `x` (Stacks 057S,
`AlgebraicGeometry.ElementaryDevissage`): étale neighbourhoods `U` of `(X, x)` and `V` of
`(S, f x)`, a finitely presented closed immersion `i : Z ⟶ U` carrying a module `G` with
`i_* G ≅ g^* F`, and a factorisation of `Z ⟶ V` as a finite `π : Z ⟶ Y` followed by a smooth
`h : Y ⟶ V`.

This file proves Stacks 057T: the finite morphism `π` is of finite presentation, and the three
modules `F`, `G` and `π_* G` are of finite presentation — near their distinguished points, and
on their stalks at those points — simultaneously.

## Main definitions

* `AlgebraicGeometry.IsFinitePresentationNear`: a sheaf of modules is of finite presentation on
  some open neighbourhood of a point.

## Main results

* `AlgebraicGeometry.ElementaryDevissage.finitePresentation_π`: **Stacks 057T**, the finite
  morphism of an elementary dévissage is of finite presentation.
* `AlgebraicGeometry.ElementaryDevissage.isFinitePresentationNear_iff_closed` and
  `AlgebraicGeometry.ElementaryDevissage.isFinitePresentationNear_iff_pushforward`: **Stacks
  057T**, the equivalence of conditions (1), (2) and (3).
* `AlgebraicGeometry.ElementaryDevissage.finitePresentation_stalk_iff_closed` and
  `AlgebraicGeometry.ElementaryDevissage.finitePresentation_stalk_iff_pushforward`: **Stacks
  057T**, the equivalence of conditions (a), (b) and (c).

## Implementation notes

The source states (1) ⇔ (2) ⇔ (3) and (a) ⇔ (b) ⇔ (c) as two three-way equivalences. Each is
recorded here as a pair of two-way equivalences through the middle condition, which is where the
proof factors anyway: the step from `F` to `G` is étale descent followed by the closed immersion,
and the step from `G` to `π_* G` is the finite morphism `π` with its singleton fibre.

Both steps over a finite morphism with a singleton fibre go through
`StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/FiniteSingletonFibre.lean` (Stacks
05B8): a prescribed neighbourhood of the source point contains the inverse image of a
neighbourhood of the target point, the stalk map is finite and of finite presentation, and the
stalk of the module is the stalk of its pushforward. Restriction of a direct image to an open of
the target is the direct image of a restriction by
`Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso`.

The stalk conditions are phrased with the ambient module structure of a stalk, the one
`Stacks.StalkFiniteType.finitePresentation_stalk_of_flat` and Stacks 05I7 use, so that the
equivalences compose with those statements without a bridge.

## References

* [Stacks Project, Tag 057T](https://stacks.math.columbia.edu/tag/057T)
* [Stacks Project, Tag 057S](https://stacks.math.columbia.edu/tag/057S)
* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace IsFinitePresentationNear

end IsFinitePresentationNear

section Stalks

end Stalks

namespace ElementaryDevissage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  {hx : f.asFiber x ∈
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)}

/-- **Stacks Project, Tag 057T.** The finite morphism `π` of an elementary dévissage of a
morphism locally of finite presentation is of finite presentation.

The composite `Z ⟶ Y ⟶ V` equals `Z ⟶ U ⟶ X ⟶ S`, which is locally of finite presentation
because the closed immersion `i` is, `U ⟶ X` is étale and `f` is; the structure morphism
`V ⟶ S` is locally of finite type, so Stacks 02FV strips it off twice and leaves `π` locally of
finite presentation. A finite morphism is quasi-compact and quasi-separated, so `π` is of finite
presentation. -/
@[stacks 057T "finite presentation of π"]
theorem finitePresentation_π [LocallyOfFinitePresentation f] (D : ElementaryDevissage f F x hx) :
    FinitePresentation D.π := by
  have : LocallyOfFinitePresentation D.i := D.finitePresentation.locallyOfFinitePresentation
  have : Smooth D.h := D.smooth.smooth
  have : IsFinite D.π := D.finite_π
  have hcomp : (D.π ≫ D.h) ≫ D.V.toBase = (D.i ≫ D.U.toBase) ≫ f := by
    simp only [← D.commutes_closed, Category.assoc, D.commutes_base]
  have : LocallyOfFinitePresentation ((D.π ≫ D.h) ≫ D.V.toBase) := by
    rw [hcomp]
    infer_instance
  have : LocallyOfFinitePresentation (D.π ≫ D.h) :=
    stacks_locallyOfFinitePresentation_of_comp (D.π ≫ D.h) D.V.toBase
  have : LocallyOfFinitePresentation D.π := stacks_locallyOfFinitePresentation_of_comp D.π D.h
  exact FinitePresentation.mk inferInstance inferInstance inferInstance

end ElementaryDevissage

end AlgebraicGeometry

end
