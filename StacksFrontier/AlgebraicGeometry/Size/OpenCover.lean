module

public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.Size.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Size under open covers, open subschemes and coproducts

If a scheme `X` is covered by opens `S i`, `i : I`, with `I` nonempty, then
`size X ≤ max #I (⨆ i, size (S i))` (Stacks 000Q). The index type must be nonempty: for empty
`I` the covering hypothesis forces `X = ∅`, while the right-hand side is `0 < ℵ₀ ≤ size X`.

It follows that an open subscheme of `X` has size at most `size X`, that size is invariant under
isomorphism, and that for an infinite cardinal `κ` a coproduct of at most `κ` schemes, each of
size at most `κ`, has size at most `κ`.

## Main results

* `AlgebraicGeometry.Scheme.size_le_of_iSup_eq_top`: the open-cover bound.
* `AlgebraicGeometry.Scheme.size_le_of_bounds`: a cardinal bounding `ℵ₀`, the number of
  affine opens and each ring of sections over an affine open bounds `Scheme.size`.
* `AlgebraicGeometry.Scheme.mk_sections_coe_opens`: `#Γ(↥U, ⊤) = #Γ(X, U)` for any open
  `U ⊆ X`.
* `AlgebraicGeometry.Scheme.size_coe_opens_le`: `size ↥U ≤ size X` for any open `U ⊆ X`.
* `AlgebraicGeometry.Scheme.size_congr`: isomorphic schemes have the same size.
* `AlgebraicGeometry.size_le_aleph0_of_isEmpty`: a scheme with empty carrier has size at most
  `ℵ₀`.
* `AlgebraicGeometry.schemeSize_coproduct_le`: a coproduct of at most `κ` schemes of size at
  most `κ` has size at most `κ`, for infinite `κ`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Cardinal

universe u

namespace AlgebraicGeometry

/-! ### Cardinal arithmetic -/

/-! ### Suprema of sizes -/

/-! ### Finite covers of affine opens -/

/-! ### Counting finite covers -/

/-! ### Sections over a finite cover -/

/-! ### The open-cover bound -/

end AlgebraicGeometry

open Cardinal CategoryTheory

namespace AlgebraicGeometry

/-- An infinite cardinal `c` dominating both the number of affine opens of `X` and each `#Γ(X, U)`
over an affine open dominates `Scheme.size X`. -/
theorem Scheme.size_le_of_bounds {X : Scheme.{u}} {c : Cardinal.{u}} (h0 : ℵ₀ ≤ c)
    (h1 : #X.affineOpens ≤ c) (h2 : ∀ U : X.affineOpens, #Γ(X, U.1) ≤ c) :
    X.size ≤ c :=
  max_le h0 (max_le h1 (ciSup_le' h2))

/-- The source of an open immersion has size at most the size of the target. -/
private theorem size_le_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    X.size ≤ Y.size := by
  refine Scheme.size_le_of_bounds (Scheme.aleph0_le_size Y) ?_ fun U => ?_
  · exact (mk_le_of_injective (f := fun U : X.affineOpens =>
      (⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩ : Y.affineOpens))
      fun _ _ h => Subtype.ext (Scheme.Hom.image_injective f
        (congrArg Subtype.val h))).trans (Scheme.mk_affineOpens_le_size Y)
  · rw [← mk_congr (f.appIso U.1).commRingCatIsoToRingEquiv.toEquiv]
    exact Scheme.mk_sections_le_size Y ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩

end AlgebraicGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Cardinal TopologicalSpace

namespace AlgebraicGeometry

/-- `Scheme.size` is invariant under isomorphism. -/
theorem Scheme.size_congr {X Y : Scheme.{u}} (e : X ≅ Y) : X.size = Y.size :=
  le_antisymm (size_le_of_isOpenImmersion e.hom) (size_le_of_isOpenImmersion e.inv)

end AlgebraicGeometry
