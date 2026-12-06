module

public import StacksFrontier.AlgebraicGeometry.Divisors.Relative.SmoothSection
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Implications
public import StacksFrontier.AlgebraicGeometry.Spaces.RegularImmersionComposition
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descending a regular immersion through a smooth morphism

An immersion whose composite with a smooth morphism is regular is itself regular, and likewise for
Koszul-regular, `H₁`-regular and quasi-regular immersions. The immersion is recovered from its
graph, which is a section of a smooth projection and hence a regular immersion, composed with a
flat base change of the given composite.

## Main definitions

* `Stacks.AlgebraicGeometry.RegularIdealSheaf.graph`: the graph of `i` relative to `f`, a section
  of the first projection of the fibre product of `i ≫ f` with `f`.

## Main results

* `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularImmersion_of_comp_of_smooth`,
  `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_comp_of_smooth`,
  `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_comp_of_smooth` and
  `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_of_comp_of_smooth` are
  Stacks 067S for regular, Koszul-regular, `H₁`-regular and quasi-regular immersions.

## References

* [Stacks Project, Tag 067S](https://stacks.math.columbia.edu/tag/067S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.RegularIdealSheaf

variable {Y X S : Scheme.{u}}

/-- The graph of `i : Y ⟶ X` relative to `f : X ⟶ S`, as a morphism into the fibre product of
`i ≫ f` and `f`. It is a section of the first projection. -/
noncomputable def graph (i : Y ⟶ X) (f : X ⟶ S) : Y ⟶ pullback (i ≫ f) f :=
  pullback.lift (𝟙 Y) i (by simp)

/-- The graph is a section of the first projection. -/
@[simp]
theorem graph_fst (i : Y ⟶ X) (f : X ⟶ S) :
    graph i f ≫ pullback.fst (i ≫ f) f = 𝟙 Y :=
  pullback.lift_fst _ _ _

/-- The graph followed by the second projection is the original morphism. -/
@[simp]
theorem graph_snd (i : Y ⟶ X) (f : X ⟶ S) :
    graph i f ≫ pullback.snd (i ≫ f) f = i :=
  pullback.lift_snd _ _ _

/-- The graph of an immersion relative to a smooth morphism is a regular immersion. -/
private theorem isRegularImmersion_graph (i : Y ⟶ X) (f : X ⟶ S) [Smooth f] :
    letI : IsImmersion (graph i f) :=
      Stacks.AlgebraicGeometry.isImmersion_of_comp_eq_id _ _ (graph_fst i f)
    IsRegularImmersion (graph i f) :=
  Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_section
    (pullback.fst (i ≫ f) f) (graph i f) (graph_fst i f)

/-- Koszul-regularity transports along an equality of immersions. The instance argument of
`IsKoszulRegularImmersion` makes the corresponding rewrite fail on the motive. -/
private theorem isKoszulRegularImmersion_congr {i j : Y ⟶ X} [IsImmersion i] [IsImmersion j]
    (h : i = j) (hi : IsKoszulRegularImmersion i) : IsKoszulRegularImmersion j := by
  subst h; exact hi

/-- **Stacks 067S** for Koszul-regular immersions. If the composite of an immersion with a smooth
morphism is Koszul-regular, the immersion is Koszul-regular. -/
@[stacks 067S "koszul_regular"]
theorem isKoszulRegularImmersion_of_comp_of_smooth
    (i : Y ⟶ X) (f : X ⟶ S) [IsImmersion i] [IsImmersion (i ≫ f)] [Smooth f]
    (hj : IsKoszulRegularImmersion (i ≫ f)) : IsKoszulRegularImmersion i := by
  have hΓim : IsImmersion (graph i f) :=
    Stacks.AlgebraicGeometry.isImmersion_of_comp_eq_id _ _ (graph_fst i f)
  have hΓ : IsKoszulRegularImmersion (graph i f) :=
    isKoszulRegularImmersion_of_isRegularImmersion _
      (isRegularImmersion_graph i f)
  have hsnd : IsKoszulRegularImmersion (pullback.snd (i ≫ f) f) :=
    Stacks.AlgebraicGeometry.isKoszulRegularImmersion_pullback_snd_of_flat (i ≫ f) f hj
  exact isKoszulRegularImmersion_congr (graph_snd i f)
    (Stacks.AlgebraicGeometry.isKoszulRegularImmersion_comp
      (graph i f) (pullback.snd (i ≫ f) f) hΓ hsnd)

end Stacks.AlgebraicGeometry.RegularIdealSheaf

end
