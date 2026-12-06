module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The comparison map of differentials for a diagram of ringed spaces

Let
```
  X' --f--> X
  |         |
  h'        h
  v         v
  S' --g--> S
```
be a commutative diagram of morphisms of ringed spaces. This file constructs the canonical
map `c : f^* Ω_{X/S} ⟶ Ω_{X'/S'}` of sheaves of `𝒪_{X'}`-modules, shows that it is the
unique map carrying the pullback of the differential `d a` of a local section `a` of `𝒪_X`
to `d (f^♯ a)`, and proves that the construction is compatible with identities and with the
vertical composition of two such diagrams.

## Main definitions

* `inverseImageSheaf` and `inverseImageStructureMap` are `h⁻¹ 𝒪_S` and the structure map
  `h⁻¹ 𝒪_S ⟶ 𝒪_X` obtained from `h^♯` by adjunction.
* `SDerivation h F` is `Der_S(𝒪_X, F)`, the `S`-derivations of `h : X ⟶ S` with values in
  a sheaf of `𝒪_X`-modules `F`, namely the derivations of `𝒪_X` relative to `h⁻¹ 𝒪_S`.
* `moduleOfDifferentials h` is `Ω_{X/S}`, the differentials of `𝒪_X` relative to
  `h⁻¹ 𝒪_S`, with universal derivation `universalDerivation h`.
* `pushforwardDerivation` is the derivation `a ↦ d (f^♯ a)` of `𝒪_X` over `h⁻¹ 𝒪_S` with
  values in `f_* Ω_{X'/S'}`, and `pushforwardDifferentialMap` is the morphism
  `Ω_{X/S} ⟶ f_* Ω_{X'/S'}` it induces.
* `differentialMap` is the comparison map `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`, the morphism adjoint
  to `pushforwardDifferentialMap`.
* `IsDifferentialMap` is the characterizing property of `differentialMap`.
* `modulePullbackComparison` is the canonical map
  `(f' ≫ f)^* M ⟶ f'^* (f^* M)` through which the composition law is stated.

## Main results

* `exists_inverseImageComparison`: the composite `h⁻¹ 𝒪_S ⟶ 𝒪_X ⟶ f_* 𝒪_{X'}` factors
  through `f_* (h'⁻¹ 𝒪_{S'})`.
* `differentialMap_isDifferentialMap` is the characterizing equation on local sections and
  `differentialMap_unique` says it determines the map; `existsUnique_differentialMap`
  packages the two.
* `differentialMap_id` and `pushforwardDifferentialMap_id` are the identity law,
  `differentialMap_comp` and `pushforwardDifferentialMap_comp` the composition law.

## Implementation notes

The relative differentials are those of the morphism of sheaves of commutative rings
`h⁻¹ 𝒪_S ⟶ 𝒪_X` on the site `Opens X`, so the universal property is the one proved in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialsRepresentable`. The comparison map is
produced on the adjoint side: by `RingedSpaceModuleAdjunction.homEquiv` a map
`f^* Ω_{X/S} ⟶ Ω_{X'/S'}` is the same as a map `Ω_{X/S} ⟶ f_* Ω_{X'/S'}`, and the latter is
obtained from the universal property applied to the derivation `a ↦ d (f^♯ a)`. Pushforward of
sheaves of modules already restricts scalars along `f^♯`, which is exactly the module structure
that derivation needs.

The functoriality statements come in two forms. On the pushforward side `modulePushforward`
is strictly functorial — `(f' ≫ f)_* = f_* ∘ f'_*` and `(𝟙 X)_* = 𝟭` hold by `rfl` — so
`pushforwardDifferentialMap_id` and `pushforwardDifferentialMap_comp` are equalities with no
comparison maps in them. Pullback is only defined as a left adjoint, so on the pullback side
the identity law identifies `differentialMap` with the counit of the adjunction and the
composition law inserts `modulePullbackComparison`, the mate of the identity
`(f' ≫ f)_* = f_* ∘ f'_*`.

Everything is at `RingedSpace.{u, u}` with `SheafOfModules.{u}`; see the module docstring of
`StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace` for why that is forced.

## References

* [Stacks Project, Tag 08RU](https://stacks.math.columbia.edu/tag/08RU)
* [Stacks Project, Tag 01UW](https://stacks.math.columbia.edu/tag/01UW), the composition law.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Stacks.Sheaves.RingedSpaceDifferentials

variable {X'' X' X S'' S' S : RingedSpace.{u, u}}

section DifferentialMap

variable (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g)

end DifferentialMap

section Functoriality

variable (f : X' ⟶ X) (f' : X'' ⟶ X') (h : X ⟶ S) (h' : X' ⟶ S') (h'' : X'' ⟶ S'')
  (g : S' ⟶ S) (g' : S'' ⟶ S') (hcomm : f ≫ h = h' ≫ g) (hcomm' : f' ≫ h' = h'' ≫ g')
  (hcomm'' : (f' ≫ f) ≫ h = h'' ≫ (g' ≫ g))

end Functoriality

end Stacks.Sheaves.RingedSpaceDifferentials

end

/-!
# The transitivity sequence of differentials on ringed spaces

Let `f : X ⟶ Y` and `g : Y ⟶ S` be morphisms of ringed spaces. The comparison maps
`differentialMap` above, applied to the two squares
```
  X --f--> Y            X --𝟙--> X
  |        |            |        |
  f ≫ g    g           f       f ≫ g
  v        v            v        v
  S --𝟙--> S            Y --g--> S
```
give a sequence
```
  f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y} ⟶ 0
```
of sheaves of `𝒪_X`-modules, and this file proves that it is exact: the second map is an
epimorphism and the sequence is exact at `Ω_{X/S}`.

## Main definitions

* `derivationConstants` is the presheaf of rings of sections annihilated by a relative
  derivation, `derivationConstantsSheaf` is it together with the sheaf condition, and
  `derivationConstantsι` / `derivationConstantsSheafι` are its inclusion into the ambient
  (pre)sheaf of rings.
* `toRelativeDifferentials f g` is the canonical map `Ω_{X/S} ⟶ Ω_{X/Y}`, the comparison map
  of the right-hand square above read through the identification of `(𝟙 X)^*` with the
  identity functor.
* `derivationOfCompEqZero` and `descOfCompEqZero` produce, from a morphism out of `Ω_{X/S}`
  annihilated by the comparison map from `f^* Ω_{Y/S}`, the relative derivation over
  `f⁻¹ 𝒪_Y` it defines and the induced morphism out of `Ω_{X/Y}`.

## Main results

* `derivation_d_inverseImageStructureMap_eq_zero`: a relative derivation of `𝒪_X` which
  annihilates `d (f^♯ b)` for every local section `b` of `𝒪_Y` annihilates the whole image of
  `f⁻¹ 𝒪_Y ⟶ 𝒪_X`, hence is a derivation over `f⁻¹ 𝒪_Y`.
* `isColimitCokernelCoforkToRelativeDifferentials` says that `Ω_{X/Y}` is a cokernel of
  `f^* Ω_{Y/S} ⟶ Ω_{X/S}`.
* `triangleDifferentials_epi` and `triangleDifferentials_exact` are Tag 0H79: the map
  `Ω_{X/S} ⟶ Ω_{X/Y}` is an epimorphism, and the two comparison maps form a short complex
  which is exact at `Ω_{X/S}`.

## Implementation notes

The `derivationConstants` construction is carried out for a derivation of an arbitrary
presheaf of commutative rings, since only the Leibniz rule and compatibility with
restriction are used; the sheaf condition is then proved on a ringed space.

Everything is stated for `RingedSpace.{u, u}` with `SheafOfModules.{u}`, matching the
comparison maps above; see the module docstring of
`StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace` for why that is forced and not
chosen.

## References

* [Stacks Project, Tag 0H79](https://stacks.math.columbia.edu/tag/0H79)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u v w

namespace Stacks.Sheaves.RingedSpaceDifferentials

section Constants

variable {E : Type u} [Category.{w} E] {R₁ R₂ : Eᵒᵖ ⥤ CommRingCat.{v}} {ψ : R₁ ⟶ R₂}
  {M : PresheafOfModules.{v} (R₂ ⋙ forget₂ CommRingCat.{v} RingCat.{v})}
  (D : PresheafOfModulesOfCommRing.Derivation' M ψ)

end Constants

section Sheaf

open TopCat.Presheaf

variable {X : RingedSpace.{u, u}}
  {M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
  (hM : TopCat.Presheaf.IsSheaf M.presheaf)
  {R₁ : (Opens X.carrier)ᵒᵖ ⥤ CommRingCat.{u}} {ψ : R₁ ⟶ X.presheaf}
  (D : PresheafOfModulesOfCommRing.Derivation' M ψ)

end Sheaf

section Crux

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
  (hM : TopCat.Presheaf.IsSheaf M.presheaf)
  {R₁ : (Opens X.carrier)ᵒᵖ ⥤ CommRingCat.{u}} {ψ : R₁ ⟶ X.presheaf}
  (D : PresheafOfModulesOfCommRing.Derivation' M ψ)

end Crux

section Triangle

variable {X Y S : RingedSpace.{u, u}}

/-- Pushforward of sheaves of modules along a morphism of ringed spaces preserves zero
morphisms. -/
instance modulePushforward_preservesZeroMorphisms (f : X ⟶ Y) :
    (RingedSpaceModuleAdjunction.modulePushforward f).PreservesZeroMorphisms where
  map_zero A B := by
    apply (SheafOfModules.forget _).map_injective
    apply PresheafOfModules.hom_ext
    intro U
    rfl

section Descent

variable (f : X ⟶ Y) (g : Y ⟶ S)
  {A : SheafOfModules.{u} (structureSheafRing X)}



end Descent

end Triangle

end Stacks.Sheaves.RingedSpaceDifferentials

end
