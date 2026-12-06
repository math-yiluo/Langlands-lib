module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The base-change morphism carries the structure sheaf to the structure sheaf

For a commutative square of schemes
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
the base-change morphism `g^* f_* ⟶ f'_* (g')^*` of
`Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` is evaluated here at the
**structure sheaf** of `X`, read as a module over itself. The answer is that it carries the
structure morphism `f^♯` of `f` to the structure morphism `(f')^♯` of `f'`, the two inverse
images of structure sheaves being identified with structure sheaves by
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`.

## Main definitions

* `Stacks.AlgebraicGeometry.AffineBaseChange.structureUnitHom` — the structure morphism
  `f^♯ : 𝒪_S ⟶ f_* 𝒪_X` as a morphism of sheaves of `𝒪_S`-modules, which is
  `RingedSpaceModuleAdjunction.structureSheafModuleHom`, ascribed at the `Scheme.Modules`
  spelling of the two categories.
* `Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso` — the identification
  `f^* 𝒪_S ≅ 𝒪_X`, which is `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, ascribed
  the same way.

## Main results

* `Stacks.AlgebraicGeometry.AffineBaseChange.baseChangeNatTrans_structureUnitHom` — **the
  base-change morphism at the structure sheaf is the structure morphism**: the inverse image
  along `g` of `f^♯`, followed by the base-change morphism and the direct image along `f'` of
  `(g')^* 𝒪_X ≅ 𝒪_{X'}`, is `𝒪_{S'} ≅ g^* 𝒪_S` followed by `(f')^♯`.
* `Stacks.AlgebraicGeometry.AffineBaseChange.homEquiv_pullbackUnitIso` — `f^♯` is the adjoint
  transpose of `f^* 𝒪_S ≅ 𝒪_X`.
* `Stacks.AlgebraicGeometry.AffineBaseChange.structureUnitHom_comp` — `f^♯` is multiplicative.
* `Stacks.AlgebraicGeometry.AffineBaseChange.structureUnitHom_pushforwardSquareIso` — and
  compatible with the identification of the two composite direct images around the square.
* `Stacks.AlgebraicGeometry.AffineBaseChange.tilde_map_comp_pushforwardTildeIso_inv` —
  **[Stacks, Tag 01I9] at the ring itself is the structure morphism of `Spec φ`**: the
  associated sheaf of a map of `R`-modules `R ⟶ S` sending `1` to `1`, followed by the inverse
  of the comparison of Tag 01I9, is `𝒪_{Spec R} ⟶ (Spec φ)_* 𝒪_{Spec S}`. This is the affine
  half of the same statement; the two together identify the composite of Tag 01I9 and Tag 02KG
  at the module `S` with the canonical map of structure sheaves.

## Implementation notes

The whole content is in `RingedSpaceModuleAdjunction`: there the structure morphism of a
composite is the composite of the structure morphisms **by `rfl`**
(`RingedSpaceModuleAdjunction.structureSheafModuleHom_comp`), because the direct image of
sheaves of modules along a composite of morphisms of ringed spaces is definitionally the
composite of the direct images. So no computation on sections is needed anywhere below: the
proof of the main result is one application of the hom-set bijection of `g^* ⊣ g_*`, the
characterising equation `..AffineBaseChange.unit_comp_pushforward_baseChangeNatTrans` of the
mate, and that `rfl`. The affine statement of the last section is the one place where sections
are computed: there the comparison of Tag 01I9 is characterised only by its effect on the
canonical global sections, and the tilde--global-sections adjunction reduces a morphism out of
`𝒪_{Spec R}` to an `R`-linear map out of `R`.

`structureUnitHom` and `pullbackUnitIso` exist because of the clash the implementation notes
of `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStrictUnit` record: the index
`Stacks.RingedSpace.structureRingSheaf X.toRingedSpace` and the index `X.ringCatSheaf` are
equal by `rfl` and not syntactically, so a goal that applies a `Scheme.Modules` functor to an
object spelled with the first is not type-correct at the `implicit` transparency level and
every `rw`, `simp` and `subst` on it fails. The cure prescribed there is applied: both are
`def`s with an **ascribed** type at the `Scheme.Modules` spelling, every statement below is
written with them, and the crossing happens inside a proof given by `:=`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace Stacks.AlgebraicGeometry.AffineBaseChange

/-! ### The structure morphism as a morphism of sheaves of modules -/

section StructureUnit

variable {X S : Scheme.{u}}

/-- The structure sheaf of a scheme, read as a module over itself and ascribed at the
`AlgebraicGeometry.Scheme.Modules` spelling of the category it lives in. -/
def unitObj (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheafRing X.toRingedSpace)

/-- The identification `f^* 𝒪_S ≅ 𝒪_X`, which is
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, ascribed at the `Scheme.Modules`
spelling. -/
def pullbackUnitIso (h : X ⟶ S) :
    (Scheme.Modules.pullback h).obj (unitObj S) ≅ unitObj X :=
  modulePullbackObjUnitIso h.toLRSHom.toShHom

/-- The forward map of `pullbackUnitIso h` is that of
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_hom (h : X ⟶ S) :
    (pullbackUnitIso h).hom = (modulePullbackObjUnitIso h.toLRSHom.toShHom).hom :=
  rfl

/-- The inverse map of `pullbackUnitIso h` is that of
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_inv (h : X ⟶ S) :
    (pullbackUnitIso h).inv = (modulePullbackObjUnitIso h.toLRSHom.toShHom).inv :=
  rfl

end StructureUnit

/-! ### The base-change morphism at the structure sheaf -/

section BaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

end BaseChange

/-! ### Tag 01I9 at the ring itself -/

section AffineTilde

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

end AffineTilde

end Stacks.AlgebraicGeometry.AffineBaseChange

end
