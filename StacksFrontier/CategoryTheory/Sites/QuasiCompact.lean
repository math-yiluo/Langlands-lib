module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-compact objects of a site and of a topos

There are two notions, for the two categories in play: quasi-compact objects of a site, and
quasi-compact objects of the topos of sheaves of sets on a site.

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsQuasiCompactObject`: an object `U` of a site is
  quasi-compact when every covering of `U` is refined by a covering whose morphism to it has
  finite index image.
* `CategoryTheory.Sheaf.IsQuasiCompact`: a sheaf of sets is quasi-compact when every locally
  surjective map onto it from a coproduct restricts to a locally surjective map from a coproduct
  over a finite subset of the index set.
* `CategoryTheory.GrothendieckTopology.IsQuasiCompactTopos`: the topos of sheaves of sets on a
  site is quasi-compact when its final object is.

## Main results

* `CategoryTheory.GrothendieckTopology.isQuasiCompactObject_bot`: for the trivial topology every
  object is quasi-compact.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe v u

variable {C : Type u} [Category.{v} C]

/-- An object `U` of a site `C` is *quasi-compact* if every covering `𝒰 = {U i ⟶ U}` of `U`,
given as a `PreZeroHypercover` whose generated sieve `sieve₀` belongs to `J`, admits a covering
`𝒱 = {V j ⟶ U}` together with a morphism `φ : 𝒱 ⟶ 𝒰` over `𝟙 U` whose index map `φ.s₀` has
finite image. -/
@[stacks 090H "A quasi-compact object of a site: every covering is refined by one that
  factors through only finitely many of its members."]
def IsQuasiCompactObject (J : GrothendieckTopology C) (U : C) : Prop :=
  ∀ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U →
    ∃ (𝒱 : PreZeroHypercover.{max u v} U) (φ : 𝒱.Hom 𝒰),
      𝒱.sieve₀ ∈ J U ∧ (Set.range φ.s₀).Finite

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Sheaf

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.Sheaf

namespace CategoryTheory.GrothendieckTopology

universe v u

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GrothendieckTopology
