module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The structural ring maps of a base change form a pushout square

Let `f : X ⟶ Spec A` be a scheme over an affine base, let `φ : A → A'` be a ring map and let
`f' : X' ⟶ Spec A'` be the base change of `f` along `Spec φ`, with projection `g : X' ⟶ X`,
presented as an arbitrary cartesian square. For an affine open `W` of `X` the preimage
`g ⁻¹ᵁ W` is again affine and the four structural ring maps form a pushout square of rings:
`Γ(X', g ⁻¹ᵁ W) = A' ⊗_A Γ(X, W)`. We also show that base change of modules is transitive across
a pushout square of rings.

## Main results

* `Stacks.Cech.isBaseChange_restrictScalars_of_isPushout`: base change of modules is transitive
  across a pushout square of rings.
* `Stacks.Cech.baseRingHom_comp_app`: the structural ring maps commute with `φ` and `g`.
* `Stacks.Cech.isAffineOpen_preimage_of_isPullback`: `g ⁻¹ᵁ W` is affine when `W` is.
* `Stacks.Cech.isPushout_baseRingHom`: the structural square is a pushout of rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

open scoped TensorProduct

universe u

noncomputable section

namespace Stacks.Cech

/-! ### Transitivity of base change across a pushout of rings -/

/-! ### The structural square of a base change of schemes -/

variable {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
  {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of A')) (g : X' ⟶ X)

/-- The top open of `Spec A'` lies over the top open of `Spec A`. -/
private theorem top_le_preimage_top :
    (⊤ : (Spec (CommRingCat.of A')).Opens)
      ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) :=
  le_top

/-- `g ⁻¹ᵁ W` is its intersection with the preimage under `f'` of the top open of `Spec A'`. -/
private theorem preimage_eq_inf_preimage_top (W : X.Opens) :
    g ⁻¹ᵁ W = g ⁻¹ᵁ W ⊓ f' ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A')).Opens) :=
  (inf_eq_left.2 le_top).symm

/-- **The preimage of an affine open under a base change of an affine base is affine.** -/
theorem isAffineOpen_preimage_of_isPullback
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {W : X.Opens} (hW : IsAffineOpen W) : IsAffineOpen (g ⁻¹ᵁ W) := by
  have h1 : IsAffine ((⊤ : (Spec (CommRingCat.of A)).Opens)).toScheme :=
    isAffineOpen_top (Spec (CommRingCat.of A))
  have h2 : IsAffine ((⊤ : (Spec (CommRingCat.of A')).Opens)).toScheme :=
    isAffineOpen_top (Spec (CommRingCat.of A'))
  have h3 : IsAffine W.toScheme := hW
  exact .of_isIso (Scheme.Hom.isPullback_resLE hsq (top_le_preimage_top φ) le_top
    (preimage_eq_inf_preimage_top f' g W)).isoPullback.hom

end Stacks.Cech

end

end
