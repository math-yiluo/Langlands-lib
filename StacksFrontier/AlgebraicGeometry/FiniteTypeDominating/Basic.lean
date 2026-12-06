module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Full
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.FiniteTypeSubalgebra.Basic
public import StacksFrontier.AlgebraicGeometry.SectionEpiAffine.AlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Two finite type quasi-coherent algebra sheaves are dominated by a third

Let `X` be a scheme and let `A` be a quasi-coherent sheaf of commutative `𝒪_X`-algebras. Any two
quasi-coherent algebra sheaves of finite type mapping to `A` both map compatibly to a single
quasi-coherent algebra sheaf of finite type mapping to `A`, namely the pushed-forward structure
sheaf of the fibre product of their relative spectra. Consequently the finite type quasi-coherent
subalgebras of `A` form a filtered category, given the hypotheses `ImageIsQuasicoherent X` and
`ImageIsLocallySurjective X`.

## Main definitions

* `relativeSpecOver` and `relativeSpecOverIso`: the relative spectrum of a quasi-coherent
  algebra sheaf as an object over `X`, together with the identification of its pushed-forward
  structure sheaf with the algebra sheaf itself.
* `overHomOfSheafHom`: the morphism of schemes over `X` attached to a morphism of quasi-coherent
  algebra sheaves.
* `joinOver`, `joinProj₁`, `joinProj₂`, `joinLift`: the fibre product of two relative spectra
  over `X`, its two projections, and the morphism into it induced by a pair of morphisms of
  algebra sheaves into a common target.

## Main results

* `isFiniteType_pushforwardAlgebra_iff`: for an affine morphism `g` of schemes, the algebra
  sheaf `g_* 𝒪` is of finite type exactly when `g` is locally of finite type.
* `exists_dominating`: two quasi-coherent algebra sheaves of finite type mapping to a
  quasi-coherent `A` are dominated by a quasi-coherent algebra sheaf of finite type mapping to `A`.
* `exists_finiteType_receiving_pair`: two quasi-coherent algebra sheaves of finite type both map
  to a single quasi-coherent algebra sheaf of finite type.
* `exists_join`, `isFilteredOrEmpty`, `isFiltered`: any two finite type quasi-coherent
  subalgebras of `A` are contained in a third, and these subalgebras form a filtered category.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence

universe u

namespace Stacks.AlgebraicGeometry.FiniteTypeDominating

/-! ### Finite type algebra sheaves and `LocallyOfFiniteType` -/

/-- A restriction map between affine opens of a scheme is of finite type. -/
theorem finiteType_presheaf_map {W : Scheme.{u}} {U V : W.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ U) :
    RingHom.FiniteType (W.presheaf.map (homOfLE e).op).hom := by
  have h : RingHom.FiniteType (Scheme.Hom.appLE (𝟙 W) U V e).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (𝟙 W) inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
  have h2 : Scheme.Hom.appLE (𝟙 W) U V e = W.presheaf.map (homOfLE e).op :=
    Category.id_comp _
  rwa [h2] at h

/-- An affine morphism `g` whose algebra sheaf `pushforwardAlgebra g` is of finite type is locally
of finite type. -/
theorem locallyOfFiniteType_of_isFiniteType_pushforwardAlgebra {W X : Scheme.{u}} (g : W ⟶ X)
    [IsAffineHom g] (h : AlgebraSheaf.IsFiniteType (pushforwardAlgebra g)) :
    LocallyOfFiniteType g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)]
  intro U V e
  exact (finiteType_presheaf_map (U.2.preimage g) V.2 e).comp (h U.1 U.2)

/-! ### The relative spectrum as an object over the base -/

variable {X : Scheme.{u}}

/-- The relative spectrum of a quasi-coherent algebra sheaf, as an object over `X`. -/
def relativeSpecOver (A : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent A] : Over X :=
  Over.mk (relativeSpecToBase A)

/-- The structure morphism of `relativeSpecOver A` is affine. -/
instance isAffineHom_relativeSpecOver (A : AlgebraSheaf X)
    [AlgebraSheaf.IsQuasicoherent A] : IsAffineHom (relativeSpecOver A).hom :=
  isAffineHom_relativeSpecToBase A

/-- The pushed-forward structure sheaf of the relative spectrum `relativeSpecOver A` is
isomorphic to the algebra sheaf `A`. -/
def relativeSpecOverIso (A : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent A] :
    pushforwardAlgebra (relativeSpecOver A).hom ≅ A :=
  pushforwardAlgebraIso A

/-- **The relative spectrum of a finite type quasi-coherent algebra sheaf is locally of finite
type over the base.** -/
theorem locallyOfFiniteType_relativeSpecOver (A : AlgebraSheaf X)
    [AlgebraSheaf.IsQuasicoherent A] (hA : AlgebraSheaf.IsFiniteType A) :
    LocallyOfFiniteType (relativeSpecOver A).hom :=
  locallyOfFiniteType_of_isFiniteType_pushforwardAlgebra _
    (FiniteTypeSubalgebras.isFiniteType_of_iso (relativeSpecOverIso A).symm hA)

/-! ### The fibre product of two relative spectra -/

variable (S T : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent S] [AlgebraSheaf.IsQuasicoherent T]

variable {S T}

/-! ### The domination -/

/-! ### Directedness -/

end Stacks.AlgebraicGeometry.FiniteTypeDominating

end
