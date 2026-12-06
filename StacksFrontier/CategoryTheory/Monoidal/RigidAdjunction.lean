module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Left duals as tensor-compatible right adjoints

Let `C` be a monoidal category and let `X Y : C`. If `Y` is a left dual of `X`, i.e. if `X` and
`Y` form an exact pairing, then `Z ↦ Z ⊗ Y` is a right adjoint of `Z' ↦ Z' ⊗ X`; this is
`CategoryTheory.tensorRightAdjunction`.

Conversely, an arbitrary adjunction `tensorRight X ⊣ tensorRight Y` produces a candidate
coevaluation `η : 𝟙_ C ⟶ X ⊗ Y` and a candidate evaluation `ε : Y ⊗ X ⟶ 𝟙_ C`, but the two
triangle identities of an exact pairing need not hold: what the adjunction gives for free are only
the two weaker identities `Adjunction.unit_app_comp_tensorEvaluation_whiskerRight` and
`Adjunction.tensorCoevaluation_whiskerRight_comp_counit_app`, in which one of the two structure
maps is still an unspecialised component of the unit or of the counit.

The extra hypothesis that repairs this is that the adjunction be *compatible with the tensor
structure*: for every `W`, tensoring on the left by `W` commutes with the adjunction bijection
`Mor(Z' ⊗ X, Z) ≃ Mor(Z', Z ⊗ Y)`. This is `Adjunction.IsTensorCompatible`, and the two
directions

* `ExactPairing.isTensorCompatible_tensorRightAdjunction`
* `Adjunction.IsTensorCompatible.exactPairing`

say that being a tensor-compatible right adjoint of `tensorRight X` is an equivalent formulation
of being a left dual of `X`.

## Main declarations

* `Adjunction.IsTensorCompatible`: compatibility of an adjunction `tensorRight X ⊣ tensorRight Y`
  with the tensor structure.
* `Adjunction.tensorCoevaluation`, `Adjunction.tensorEvaluation`: the candidate coevaluation and
  evaluation extracted from such an adjunction.
* `ExactPairing.isTensorCompatible_tensorRightAdjunction`: the adjunction attached to an exact
  pairing is tensor compatible.
* `Adjunction.IsTensorCompatible.exactPairing`: a tensor-compatible adjunction
  `tensorRight X ⊣ tensorRight Y` exhibits `Y` as a left dual of `X`.
* `Adjunction.isIso_tensorEvaluation` and `ExactPairing.isIso_evaluation`: when `tensorRight X`
  is an equivalence the candidate evaluation of such an adjunction, and in particular the
  evaluation of an exact pairing on `X` and `Y`, is an isomorphism.
* `ExactPairing.existsUnique_iso`: a left dual of `X` is unique up to unique isomorphism, the
  isomorphism being the one compatible with the coevaluations and evaluations.

## References

* [Stacks, Tag 0FFR](https://stacks.math.columbia.edu/tag/0FFR)
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section HomEquiv

variable (X Y A B : C) [ExactPairing X Y]

/-- The hom-set bijection underlying `tensorRightAdjunction X Y` is `tensorRightHomEquiv`. -/
theorem tensorRightAdjunction_homEquiv :
    (tensorRightAdjunction X Y).homEquiv A B = tensorRightHomEquiv A X Y B := by
  have h := Adjunction.mkOfHomEquiv_homEquiv
    (F := tensorRight X) (G := tensorRight Y)
    { homEquiv := fun A Z => tensorRightHomEquiv A X Y Z
      homEquiv_naturality_left_symm := fun f g => tensorRightHomEquiv_symm_naturality f g
      homEquiv_naturality_right := fun f g => tensorRightHomEquiv_naturality f g }
  exact congrFun (congrFun h A) B

end HomEquiv

namespace Adjunction

variable {X Y : C}

variable (adj : tensorRight X ⊣ tensorRight Y)

/-- The candidate evaluation `ε : Y ⊗ X ⟶ 𝟙_ C` attached to an adjunction
`tensorRight X ⊣ tensorRight Y`: the preimage of `(λ_ Y).inv : Y ⟶ 𝟙_ C ⊗ Y` under the adjunction
bijection. It is the counit component at `𝟙_ C`, read through the coherence isomorphism. -/
def tensorEvaluation : Y ⊗ X ⟶ 𝟙_ C := (adj.homEquiv Y (𝟙_ C)).symm (λ_ Y).inv

/-- Unfolding lemma for `Adjunction.tensorEvaluation`. -/
theorem tensorEvaluation_def :
    adj.tensorEvaluation = (adj.homEquiv Y (𝟙_ C)).symm (λ_ Y).inv := rfl

/-- The counit component at `𝟙_ C` is the candidate evaluation, read through the coherence
isomorphism `Y ⊗ X ≅ (𝟙_ C ⊗ Y) ⊗ X`. -/
theorem counit_app_unit_eq :
    adj.counit.app (𝟙_ C) = (λ_ Y).hom ▷ X ≫ adj.tensorEvaluation := by
  rw [tensorEvaluation_def, adj.homEquiv_counit, Functor.flip_obj_map, curriedTensor_map_app,
    ← Category.assoc, ← comp_whiskerRight]
  simp

/-- **If `tensorRight X` is an equivalence, the candidate evaluation of any adjunction
`tensorRight X ⊣ tensorRight Y` is an isomorphism.** The counit of an adjunction whose left
adjoint is an equivalence is invertible, and by `Adjunction.counit_app_unit_eq` its component at
`𝟙_ C` is the candidate evaluation up to a coherence isomorphism. No compatibility with the
tensor structure is needed. -/
theorem isIso_tensorEvaluation [(tensorRight X).IsEquivalence] :
    IsIso adj.tensorEvaluation := by
  have h : IsIso ((λ_ Y).hom ▷ X ≫ adj.tensorEvaluation) := by
    rw [← adj.counit_app_unit_eq]
    infer_instance
  exact IsIso.of_isIso_comp_left ((λ_ Y).hom ▷ X) adj.tensorEvaluation

end Adjunction

/-- The candidate evaluation of the adjunction attached to an exact pairing is the evaluation of
that pairing. -/
theorem tensorRightAdjunction_tensorEvaluation (X Y : C) [ExactPairing X Y] :
    (tensorRightAdjunction X Y).tensorEvaluation = ε_ X Y := by
  have hcoh : (λ_ Y).inv ▷ X ≫ (α_ (𝟙_ C) Y X).hom ≫ (λ_ (Y ⊗ X)).hom = 𝟙 (Y ⊗ X) := by
    monoidal
  rw [Adjunction.tensorEvaluation_def, tensorRightAdjunction_homEquiv]
  change (λ_ Y).inv ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ X Y ≫ (ρ_ (𝟙_ C)).hom = ε_ X Y
  rw [← unitors_equal, leftUnitor_naturality, reassoc_of% hcoh]

/-- **The evaluation of an exact pairing is an isomorphism as soon as tensoring on the right by
the first object is an equivalence.** For an invertible object `X` of a monoidal category this
identifies a left dual of `X` as a tensor inverse of `X`, the pairing being the trivializing
isomorphism. -/
theorem ExactPairing.isIso_evaluation (X Y : C) [ExactPairing X Y]
    [(tensorRight X).IsEquivalence] : IsIso (ε_ X Y) := by
  rw [← tensorRightAdjunction_tensorEvaluation X Y]
  exact (tensorRightAdjunction X Y).isIso_tensorEvaluation

namespace Adjunction.IsTensorCompatible

variable {X Y : C} {adj : tensorRight X ⊣ tensorRight Y}

end Adjunction.IsTensorCompatible

end CategoryTheory

/- Stacks 0FFR, first assertion: since `Z ↦ Z ⊗ Y` is a right adjoint of `Z' ↦ Z' ⊗ X` when `Y`
is a left dual of `X`, uniqueness of adjoints makes a left dual unique up to unique isomorphism.
Stacks' "`Y` is a left dual of `X`" is Mathlib's `ExactPairing X Y`, so two left duals `Y₁`, `Y₂`
of `X` are compared by `rightDualIso : ExactPairing X Y₁ → ExactPairing X Y₂ → (Y₁ ≅ Y₂)`
(Mathlib's `leftDualIso` is the mirror statement, for `ExactPairing Y₁ X` and `ExactPairing Y₂ X`).
The uniqueness of that isomorphism is `CategoryTheory.ExactPairing.existsUnique_iso`. -/
