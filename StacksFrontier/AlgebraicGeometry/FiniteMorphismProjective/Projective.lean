module

public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.PushforwardEmbedding
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
public import StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Bundle
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine
public import StacksFrontier.AlgebraicGeometry.TopDegreeFiniteType.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A finite morphism is projective

[Stacks, Tag 0B3I]. A finite morphism `f : X ⟶ S` is projective: `X` is, over `S`, a closed
subscheme of the projective bundle `𝐏(f_*𝒪_X)`.

The module `f_*𝒪_X` is quasi-coherent because `f` is affine (Tag 01SA) and of finite type because
`f` is finite (Tag 01PB). The closed immersion `X ⟶ 𝐏(f_*𝒪_X) = Proj_S(Sym(f_*𝒪_X))` over `S` is
`Stacks.FiniteMorphismProjective.embedding`: over an affine open `V = Spec R` of the base with
`f⁻¹(V) = Spec A`, it is the closed immersion of `Spec A` into the standard chart `D₊(1)` of
`Proj Sym_R(A)` cut out by the surjection `Sym_R(A)_{(1)} → A`, and these local morphisms glue.

## Main results

* `Stacks.FiniteMorphismProjective.isFiniteType_structurePushforward`: `f_*𝒪_X` is of finite type
  for a finite `f`.
* `Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine`: a finite morphism over
  an affine base is projective, through the H-projective route of
  `Stacks.FiniteMorphismProjective.isHProjective_of_isFinite_of_isAffine` and Tag 01W9.
* `Stacks.FiniteMorphismProjective.isProjective_of_isFinite`: **Tag 0B3I**, a finite morphism
  over an arbitrary base is projective.

## References

* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01W9](https://stacks.math.columbia.edu/tag/01W9)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Stacks.FiniteMorphismProjective

universe u

/-! ### Over an affine base -/

/-! ### The pushforward of the structure sheaf -/

/-- **`f_*𝒪_X` is of finite type for a finite morphism.** This is Tag 01PB read through the
definition of finiteness, in the form
`Stacks.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_pushforward_of_isFinite`. -/
public instance isFiniteType_structurePushforward {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] :
    (structurePushforward f).IsFiniteType :=
  Stacks.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_pushforward_of_isFinite f _

/-! ### Tag 0B3I -/

/-- **A finite morphism is projective.** For a finite `f : X ⟶ S` over an arbitrary base scheme,
`X` is, over `S`, a closed subscheme of the projective bundle `𝐏(f_*𝒪_X)` of a quasi-coherent
module of finite type.

The module is `f_*𝒪_X`, quasi-coherent by Tag 01SA and of finite type by Tag 01PB, and the closed
immersion is `Stacks.FiniteMorphismProjective.embedding`, which is a morphism over the base by
`Stacks.FiniteMorphismProjective.embedding_comp_toBase` and a closed immersion by
`Stacks.FiniteMorphismProjective.isClosedImmersion_embedding`. -/
@[stacks 0B3I]
public theorem isProjective_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] :
    AlgebraicGeometry.StacksIsProjective f :=
  ⟨structurePushforward f, inferInstance, inferInstance,
    Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent _, embedding f,
    isClosedImmersion_embedding f, embedding_comp_toBase f⟩

end Stacks.FiniteMorphismProjective

end
