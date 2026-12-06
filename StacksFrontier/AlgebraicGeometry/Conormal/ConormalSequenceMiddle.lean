module

public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRelationSheaves
public import StacksFrontier.AlgebraicGeometry.Conormal.AffineModel
public import StacksFrontier.AlgebraicGeometry.Conormal.RestrictIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ConormalAffineCotangent.Sections
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.Functoriality.AffineChartMap
public import StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleDual.Evaluation
public import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent
public import StacksFrontier.Topology.Sheaves.Modules.Exactness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Affine charts of a chain of immersions

Let `Z --i--→ Y --j--→ X` be immersions of schemes. This file collects the local material
needed to read the conormal sheaves of `i`, of `j` and of `i ≫ j` simultaneously: a notion of
*chart* for the chain, the fact that the charts of a chain cover, the affine formula of
[Stacks Project, Tag 01R4] for the left-hand map of the conormal sequence over a chart, and the
commutative-algebra exactness statement that the conormal sequence is an instance of.

## Main definitions

* `Stacks.Immersion.ConormalChart`: an affine open `V ⊆ X` with affine preimage in `Y`, over
  which all three immersions are cut out by ideals, together with the three affine models.
* `Stacks.Immersion.conormalLeftMap`: the canonical map
  `i^* 𝒞_{Y/X} ⟶ 𝒞_{Z/X}` of [Stacks Project, Tag 01R4] for the square with horizontal maps
  `i ≫ j` and `j` and vertical maps `i` and `𝟙_X`.

## Main results

* `Stacks.Conormal.exact_mapCotangent_comap`: for a surjective ring map `R ⟶ S` with kernel `J`
  and an ideal `K ⊆ S` with preimage `I ⊆ R`, the sequence `J/J² ⟶ I/I² ⟶ K/K²` is exact at
  `I/I²`.
* `Stacks.Immersion.exists_conormalChart`: every point of `Z` lies over a chart contained in a
  prescribed open of `X`.
* `Stacks.Immersion.ConormalChart.leftMap_toCotangent`: over a chart, the left-hand map of the
  conormal sequence carries the class of `k` in `K/K²` to the class of `k` in `J/J²`.
* `Stacks.Immersion.exact_of_chartwise`: a short complex of `𝒪_Z`-modules whose sections over
  the preimages of the charts are exact is exact.
* `RingedSpaceModuleAdjunction.unit_id_app`: the unit of `(𝟙)^* ⊣ (𝟙)_*` is the inverse
  of the identification of pullback along an identity with the identity functor, and
  `RingedSpaceModuleAdjunction.homEquiv_id_eq`: transposing along that adjunction is
  precomposition with that identification.

## Implementation notes

`Stacks.Immersion.iso_inv_hom_apply` and `Stacks.Immersion.iso_hom_inv_apply` record the round
trips of an isomorphism of modules on elements; injectivity of the inverse is
`Stacks.ConormalSequenceTwoImmersions.injective_iso_inv`. They are stated separately because the
isomorphisms they are used at —
the affine identifications of [Stacks Project, Tag 01R3] part (2) — have very large types, and
the round trip has to be proved once, generically, rather than unfolded at each use.

The three ideals of a chart are not parameters: they are the kernels of the maps on sections of
the three immersions over the chart, which is what makes them comparable to one another. The
affine models are parameters, because [Stacks Project, Tag 01R3] part (2) takes one.

Exactness of a complex of sheaves of modules is detected on stalks
(`AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact`), and a germ at a point
of `Z` is represented over the preimage of a chart because the charts refine any open of `X`
and every open of `Z` is the preimage of one.

## References

* [Stacks Project, Tag 062S](https://stacks.math.columbia.edu/tag/062S)
* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction 
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open Stacks.ClosedImmersion Stacks.ClosedImmersion.AffineConormal
open Stacks.ClosedImmersion.IdealSheafAffine

universe u

/-! ### The conormal sequence of a quotient, on rings -/

namespace Stacks.Conormal

end Stacks.Conormal

/-! ### The adjunction along an identity -/

namespace RingedSpaceModuleAdjunction

end RingedSpaceModuleAdjunction

namespace Stacks.Immersion

variable {Z Y X : Scheme.{u}}

/-! ### Sectionwise bookkeeping -/

/-! ### Affine models over an open inside the coborder -/

/-- **An affine open inside the coborder of the range of an immersion carries an affine model.**
The scheme-theoretic intersection of the source with the open is the spectrum of a quotient of
the ring of functions on the open, compatibly with `AlgebraicGeometry.IsAffineOpen.isoSpec`,
because over such an open the immersion restricts to a closed immersion. -/
theorem exists_affineModel_of_le_coborderRange (f : Z ⟶ X) [IsImmersion f] (U : X.Opens)
    (hU : IsAffineOpen U) (hUc : U ≤ f.coborderRange) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback f U.ι ≅ Spec (quotRing I)),
      pullback.snd f U.ι ≫ hU.isoSpec.hom = e.hom ≫ quotImmersion Γ(X, U) I :=
  Stacks.Conormal.exists_affineModel_of_resLE f U hU
    (isClosedImmersion_resLE_of_le_coborderRange f U hUc)

/-- **The map on sections of an immersion over an affine open inside the coborder of its range is
surjective.** Over such an open the immersion is a closed immersion of affine schemes. -/
theorem surjective_app_of_le_coborderRange (f : Z ⟶ X) [IsImmersion f] (U : X.Opens)
    (hU : IsAffineOpen U) (hUc : U ≤ f.coborderRange) :
    Function.Surjective (f.app U).hom := by
  obtain ⟨I, e, he⟩ := exists_affineModel_of_le_coborderRange f U hU hUc
  have h := Stacks.Conormal.surjective_appLE_of_affineModel f U hU I e he
  rwa [Scheme.Hom.appLE_eq_app] at h

/-! ### Charts of a chain of immersions -/

namespace ConormalChart

variable {i : Z ⟶ Y} {j : Y ⟶ X}

end ConormalChart

/-! ### The left-hand map of the conormal sequence -/

/-! ### Exactness from exactness over the charts -/

end Stacks.Immersion

end
