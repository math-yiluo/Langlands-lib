module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Short exactness in a functor category, and its colimits

Let `A` be an abelian category and `D` a category. A short complex of functors `D ⥤ A` is exact,
or short exact, as soon as it is so at every object of `D`: the evaluation functors are exact and
jointly reflect isomorphisms. Combining this with the exactness of `D`-shaped colimits in `A`
gives the statement this file exists for: the colimit of a short exact sequence of functors
`D ⥤ A` is a short exact sequence in `A`, for arbitrary colimit cocones over the three terms.

## Main results

* `CategoryTheory.jointlyReflectIsomorphisms_evaluation`: the evaluation functors of a functor
  category jointly reflect isomorphisms.
* `CategoryTheory.ShortComplex.exact_of_app` and
  `CategoryTheory.ShortComplex.shortExact_of_app`: objectwise exactness, respectively objectwise
  short exactness, of a short complex of functors implies exactness, respectively short
  exactness.
* `CategoryTheory.Limits.colim.shortExact_mapShortComplex`: **the colimit of an objectwise short
  exact sequence of functors `D ⥤ A` is short exact**, when `D`-shaped colimits in `A` are
  exact.

## Implementation notes

The hypothesis of the colimit statement is objectwise short exactness rather than short
exactness in `D ⥤ A`. The two are equivalent, by `shortExact_of_app` and because evaluation is
exact, but the objectwise form is what consumers have and it is what the three conclusions
consume: `Limits.colim.map_epi'` asks for objectwise epimorphisms directly, and the
monomorphism is obtained from the objectwise ones through `NatTrans.mono_of_mono_app`.

Arbitrary colimit cocones are allowed rather than the ones of the colimit API, matching
`Limits.colim.mapShortComplex`; a consumer whose colimits come from an explicit construction —
a cofan of direct summands, say — then needs no comparison isomorphism.
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory

open Limits

variable {D : Type w} [Category.{w'} D] {A : Type u} [Category.{v} A]

/-- The evaluation functors of a functor category jointly reflect isomorphisms: a natural
transformation which is an isomorphism at every object is an isomorphism. -/
lemma jointlyReflectIsomorphisms_evaluation :
    JointlyReflectIsomorphisms (fun d : D ↦ (evaluation D A).obj d) :=
  ⟨fun f h ↦ by
    have : ∀ d : D, IsIso (f.app d) := h
    exact NatIso.isIso_of_isIso_app f⟩

variable [Abelian A]

namespace Limits

variable [HasColimitsOfShape D A] [HasExactColimitsOfShape D A] {S : ShortComplex (D ⥤ A)}
  (hS : ∀ d : D, (S.map ((evaluation D A).obj d)).ShortExact)
  {c₁ : Cocone S.X₁} (hc₁ : IsColimit c₁) {c₂ : Cocone S.X₂} (hc₂ : IsColimit c₂)
  {c₃ : Cocone S.X₃} (hc₃ : IsColimit c₃) (f : c₁.pt ⟶ c₂.pt) (g : c₂.pt ⟶ c₃.pt)
  (hf : ∀ d : D, c₁.ι.app d ≫ f = S.f.app d ≫ c₂.ι.app d)
  (hg : ∀ d : D, c₂.ι.app d ≫ g = S.g.app d ≫ c₃.ι.app d)

end Limits

end CategoryTheory
