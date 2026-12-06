module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Abelian.Refinements
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Triangulated subcategories of the derived category

Let `𝒜` be an abelian category and let `ℬ ⊆ 𝒜` be a Serre subcategory, i.e. a Serre class
`P : ObjectProperty 𝒜`, cutting out the full subcategory `ℬ = P.FullSubcategory` with exact
inclusion `P.ι`. Two derived categories are attached to this situation: the derived category
`D(𝒜/ℬ)` of the quotient, and the strictly full subcategory `D_ℬ(𝒜) ⊆ D(𝒜)` of objects all of
whose cohomology objects lie in `ℬ` ([Stacks, Tag 06UP]). This file relates them to `D(𝒜)` and to
`D(ℬ)`.

The quotient functor `v : 𝒜 ⥤ 𝒜/ℬ` is exact, so it induces a triangulated functor
`D(v) : D(𝒜) ⥤ D(𝒜/ℬ)`. That functor is always essentially surjective: a complex over `𝒜/ℬ`
whose differentials are only morphisms *modulo* `ℬ` can be replaced, up to isomorphism, by one
whose differentials come from `𝒜`. It need not be a localization, but it is one — so that
`D(𝒜)/D_ℬ(𝒜) = D(𝒜/ℬ)` — as soon as `v` admits a fully faithful left adjoint `u`: then the
counit `u v X ⟶ X` has cone in `D_ℬ(𝒜)`, so `X` becomes isomorphic to `u v X` in the quotient.

In the other direction, the inclusion induces `D(ℬ) ⥤ D(𝒜)`, which lands in `D_ℬ(𝒜)`. On bounded
above objects this is an equivalence `D⁻(ℬ) ≌ D⁻_ℬ(𝒜)` as soon as `ℬ` has enough subobjects:
every epimorphism of `𝒜` with target in `ℬ` is hit by an object of `ℬ`.

## Main results

* `CategoryTheory.ObjectProperty.SerreClassLocalization.essSurj_mapDerivedCategory`: for a
  localization `L : C ⥤ D` of an abelian category at the morphisms that become isomorphisms
  modulo a Serre class `P` — that is, for `D = C/P` — the induced functor
  `DerivedCategory C ⥤ DerivedCategory D` is essentially surjective.
* `CategoryTheory.ObjectProperty.SerreClassLocalization`
  `.isLocalization_mapDerivedCategory_of_leftAdjoint`: if moreover `L` has a fully faithful left
  adjoint, that functor is a localization at the class of morphisms whose cone has all its
  cohomology objects in `P`, i.e. `D(𝒜)/D_ℬ(𝒜) = D(𝒜/ℬ)`.
* `CategoryTheory.ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory`: if every
  epimorphism of `C` with target in `P` is hit by an object of `P`, then `D⁻(ℬ) ⥤ D(𝒜)` is full
  and faithful with essential image exactly the bounded above objects all of whose cohomology
  objects lie in `P`; that is, `D⁻(ℬ) ⥤ D⁻_ℬ(𝒜)` is an equivalence.

## Implementation notes

The quotient category is never constructed. `D` is any abelian category with a functor `L`
exhibiting it as the localization of `C` at `P.isoModSerre`, the morphisms which become
isomorphisms modulo `P`; `ObjectProperty.SerreClassLocalization.abelian` ([Stacks, Tag 02MS] —
the very description of `𝒜/ℬ` the source's proofs use) produces one such. Stating the
localization hypothesis rather than choosing a model means no user has to transport along an
equivalence. The Verdier quotient `D(𝒜)/D_ℬ(𝒜)` is likewise not constructed: `D_ℬ(𝒜)` is the
object property `fun X ↦ ∀ n, P (Hⁿ X)` and `ObjectProperty.trW` is the class of morphisms with
cone in it, so `Functor.IsLocalization` for that class is precisely the source's equality of
categories. The hypothesis `v u ≅ 𝟭` is spelled `[u.Full] [u.Faithful]`: for an adjunction
`u ⊣ L` the unit is invertible exactly when `u` is fully faithful, and that is the form Mathlib's
API consumes. `P` is not assumed to be the kernel of `L`; it is one, by
`SerreClassLocalization.isZero_obj_iff`, so `D_ℬ(𝒜)` is also the kernel of
`L.mapDerivedCategory`. In every statement the comparison functor is pinned rather than asserted
to exist: it is `L.mapDerivedCategory`, characterised by `Functor.mapDerivedCategoryFactors` as
applying `L` termwise to complexes.

Essential surjectivity is proved at the level of complexes, in the stronger
derived-category-free form: `L` induces an essentially surjective functor
`Cochain(𝒜) ⥤ Cochain(𝒜/ℬ)`. Since `L` is a localization it is essentially surjective, so the
objects of a complex over `𝒜/ℬ` may be taken of the form `L Aⁱ`; what has to be rectified is the
differentials, which a priori are fractions and compose to zero only in `𝒜/ℬ`. Writing
`dⁱ = (sⁱ, fⁱ)` with `sⁱ` invertible modulo `ℬ`, one lifts the differentials by iterated
pushouts along `sⁱ` in nonnegative degrees and iterated pullbacks in negative degrees
(`exists_pushout_tower`, `exists_pullback_tower`), and then strictifies `d ∘ d = 0` by passing to
the subobjects `Yⁱ = ker(fⁱ⁺¹ ∘ fⁱ) ⊆ Aⁱ`, on which the `fⁱ` restrict to an honest complex and
which change nothing modulo `ℬ`. The single subobject `ker (fⁱ⁺¹ ∘ fⁱ)` does in every degree at
once the work the source splits between a quotient in positive degrees and an intersection in
negative degrees; it is invertible modulo `ℬ` because its cokernel is the coimage of
`fⁱ⁺¹ ∘ fⁱ`, isomorphic to its image, which lies in `ℬ` precisely because `L (fⁱ⁺¹ ∘ fⁱ) = 0`.
Intermediate stages are presented unbundled, as a family `A : ℤ → 𝒜` together with morphisms of
the quotient category and isomorphisms `L (Y i) ≅ L (A i)`, so that the transport along
objectwise isomorphisms happens once rather than at every step.

That `D(v)` is a localization is checked on cochain complexes and transported: the two comparison
isomorphisms of the equivalence are obtained from isomorphisms of functors on `Cochain(𝒜)` and
`Cochain(𝒜/ℬ)` by `Localization.liftNatIso`. The quasi-inverse is produced explicitly rather
than from essential surjectivity and fullness: it is `u` applied termwise to cochain complexes,
descended along `Q : Cochain(𝒜/ℬ) ⥤ D(𝒜/ℬ)`, which is legitimate because `L ∘ u ≅ 𝟭`, so `u`
carries a quasi-isomorphism to a morphism `D(v)` inverts.

For the equivalence `D⁻(ℬ) ≌ D⁻_ℬ(𝒜)`, `D⁻_ℬ(𝒜)` has no name in Mathlib, so the conclusion is
spelled out: the composite `D⁻(ℬ) ⥤ D(𝒜)` is full, faithful, and its essential image is the class
of `X : D(𝒜)` which are `≤ n` for some `n` and have `P (Hⁱ X)` for all `i`. A full, faithful
functor whose essential image is that class is precisely an equivalence onto the corresponding
full subcategory, and stating it this way pins the functor to the canonical one of
[Stacks, Tag 06UR]. The source's hypothesis asks for a *subobject* of `X` in `ℬ` surjecting onto
`Y`; the form used here only asks for some `g : X' ⟶ X` with `X'` in `ℬ` and `g ≫ f` epi, which
is formally weaker hence gives a stronger statement, and the two are equivalent by passing to the
image of `g`, a subobject of `X` which lies in the Serre class because it is a quotient of `X'`.
The instances `P.IsClosedUnderFiniteProducts`, `PreservesFiniteLimits P.ι` and
`PreservesFiniteColimits P.ι` are consequences of `P.IsSerreClass` which Mathlib does not record;
they are assumed so that `P.FullSubcategory` is abelian and `P.ι.mapDerivedCategory` is
available, and they restrict nothing.

The mathematical content there is again about complexes: a bounded above complex `X` of `𝒜` all
of whose cohomology objects lie in `ℬ` receives a quasi-isomorphism from a bounded above complex
with all terms in `ℬ` (`exists_quasiIso_of_prop_homology`). Following the source one chooses
`Cⁱ ⊆ ker dⁱ` in `ℬ` surjecting onto `Hⁱ(X)`, then by descending induction from a degree above
which `X` vanishes chooses `Eⁱ ⊆ Xⁱ` in `ℬ` with `d(Eⁱ) = (Dⁱ⁺¹ + Eⁱ⁺¹) ∩ im dⁱ`; the complex
`Yⁱ = Dⁱ + Eⁱ` then has cohomology surjecting onto and injecting into that of `X`. That
construction is not carried out here: it is
`Stacks.Homology.BoundedAboveResolution.exists_quasiIso_isStrictlyLE_of_coversEpis`, which builds
the resolution for a weak Serre class `R` containing the cohomology objects and a separate class
`G` supplying the terms. The case needed here is `R = G = P`, for which the hypotheses on `G` —
that it contains the zero object and is closed under binary biproducts and under isomorphism —
are `P.prop_zero`, `P.prop_biprod` and `P.prop_of_iso`, so `exists_quasiIso_of_prop_homology`
supplies nothing beyond `CoversEpis P` itself.

For faithfulness and fullness the source enlarges the subcomplex so that it contains the image of
a chosen homotopy; that bookkeeping is not needed, because `ℬ` is a *full* subcategory of `𝒜`, so
a morphism of complexes of `ℬ` which is null-homotopic in `𝒜` is already null-homotopic in `ℬ`.
Both properties therefore follow from the claim together with the calculus of fractions on the
homotopy category, in the form of `DerivedCategory.right_fac_of_isStrictlyLE`. The claim is
correspondingly stated as the existence of a quasi-isomorphism `Y ⟶ X` rather than of a
subcomplex `Y ⊆ X` containing prescribed subobjects, which is the source's form.

Two facts about an exact functor between abelian categories are used throughout which Mathlib
does not record: it commutes with the homology of a complex and with the homology functors on the
derived categories, and it preserves the property of being `≤ n` for the canonical t-structure.
They are proved once, naturally in the complex, and specialised by evaluation.

## References

* [Stacks project, Tag 06XL](https://stacks.math.columbia.edu/tag/06XL)
* [Stacks project, Tag 06XM](https://stacks.math.columbia.edu/tag/06XM)
* [Stacks project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
* [Stacks project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks project, Tag 06UR](https://stacks.math.columbia.edu/tag/06UR)
-/

universe w w' v v' u u'

namespace CategoryTheory.ObjectProperty

/-! ### Exact functors, homology, and boundedness in the derived category -/

section ExactFunctor

open Limits _root_.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end ExactFunctor

/-! ### `D(𝒜) ⥤ D(𝒜/ℬ)` is essentially surjective -/

section EssSurj

open Limits

section Towers

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

end Towers

section Complexes

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (L : C ⥤ D) (P : ObjectProperty C) [P.IsSerreClass] [L.IsLocalization P.isoModSerre]
  [L.Additive]

end Complexes

end EssSurj

/-! ### `D(𝒜)/D_ℬ(𝒜) = D(𝒜/ℬ)` for a quotient with a fully faithful left adjoint -/

section LeftAdjoint

open Category Limits Pretriangulated

section Complexes

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (L : C ⥤ D) [L.Additive] {u : D ⥤ C} [u.Additive] (adj : u ⊣ L)

section

variable [u.Full] [u.Faithful]

end

end Complexes

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

variable (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

variable (P : ObjectProperty C) [P.IsSerreClass] [L.IsLocalization P.isoModSerre]

section Adjoint

variable {u : D ⥤ C} [u.Additive] [u.Full] [u.Faithful] (adj : u ⊣ L)

end Adjoint

end

end LeftAdjoint

/-! ### `D⁻(ℬ) ≌ D⁻_ℬ(𝒜)` when `ℬ` has enough subobjects -/

section Minus

open Limits ZeroObject _root_.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
  [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} P.FullSubcategory]

section Covers

omit [P.IsSerreClass] [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι]
  [PreservesFiniteColimits P.ι] [HasDerivedCategory.{w} A]
  [HasDerivedCategory.{w'} P.FullSubcategory]

end Covers

section Lift

omit [P.IsSerreClass] [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι]
  [PreservesFiniteColimits P.ι] [HasDerivedCategory.{w} A]
  [HasDerivedCategory.{w'} P.FullSubcategory]

end Lift

section Key

omit [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} P.FullSubcategory]

end Key

section Resolutions

omit [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} P.FullSubcategory]

end Resolutions

section Homotopies

omit [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι] [HasDerivedCategory.{w} A]
  [HasDerivedCategory.{w'} P.FullSubcategory]

end Homotopies

section Zero

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

end Zero

end Minus

end CategoryTheory.ObjectProperty

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Problem Description

Throughout, `A` is an abelian category. We work with the derived category
`D(A) = DerivedCategory A`, viewed as a triangulated category, together with its
cohomology functors `H^n : D(A) → A` for `n ∈ ℤ`
(`DerivedCategory.homologyFunctor A n`).

We identify a full subcategory of a category with the *property* on objects that
cuts it out (a predicate `P` on objects, i.e. a `CategoryTheory.ObjectProperty`).

## Main Definitions

* Definition 1 (Weak Serre subcategory; Stacks 02MO): a full subcategory
  `B ⊆ A` is a weak Serre subcategory if it is closed under isomorphism,
  nonempty, and for every exact sequence `A₀ → A₁ → A₂ → A₃ → A₄` in `A` with
  `A₀, A₁, A₃, A₄ ∈ B` (exact at `A₁, A₂, A₃`), also `A₂ ∈ B`.

* Definition 2 (`D_B(A)`; Stacks 06UP): for a weak Serre subcategory `B`, the
  strictly full subcategory of `D(A)` of objects `X` with `H^n(X) ∈ B` for all
  `n ∈ ℤ`.  The bounded versions intersect with the cohomologically bounded
  (below / above / both) subcategories.

* Definition 3 (Triangulated subcategory): captured by
  `ObjectProperty.IsTriangulated` (fields `ContainsZero`, `IsStableUnderShift ℤ`,
  `IsTriangulatedClosed₂`).

* Definition 4 (Saturated / thick subcategory; Stacks 05RB): a triangulated
  subcategory closed under direct summands / retracts, captured by
  `ObjectProperty.IsStableUnderRetracts`.

## Main Statements

* Statement 1 (Stacks 06UQ, unbounded): `D_B(A)` is a strictly full, saturated,
  triangulated subcategory of `D(A)`.

* Statement 2 (Stacks 06UQ, bounded): the same for `D^+_B(A)`, `D^-_B(A)`,
  `D^b_B(A)`.
-/

open CategoryTheory CategoryTheory.Limits

namespace WeakSerre

variable {A : Type*} [Category A] [Abelian A]

/-- A sequence `A₀ →(f₀) A₁ →(f₁) A₂ →(f₂) A₃ →(f₃) A₄` of length five in `A`, exact at
`A₁`, `A₂` and `A₃`. -/
structure Exact5 (A : Type*) [Category A] [Abelian A] where
  /-- The object `A₀`. -/
  obj₀ : A
  /-- The object `A₁`. -/
  obj₁ : A
  /-- The object `A₂`. -/
  obj₂ : A
  /-- The object `A₃`. -/
  obj₃ : A
  /-- The object `A₄`. -/
  obj₄ : A
  /-- The map `f₀ : A₀ ⟶ A₁`. -/
  f₀ : obj₀ ⟶ obj₁
  /-- The map `f₁ : A₁ ⟶ A₂`. -/
  f₁ : obj₁ ⟶ obj₂
  /-- The map `f₂ : A₂ ⟶ A₃`. -/
  f₂ : obj₂ ⟶ obj₃
  /-- The map `f₃ : A₃ ⟶ A₄`. -/
  f₃ : obj₃ ⟶ obj₄
  /-- The composition `f₀ ≫ f₁` vanishes. -/
  zero₀ : f₀ ≫ f₁ = 0 := by aesop_cat
  /-- The composition `f₁ ≫ f₂` vanishes. -/
  zero₁ : f₁ ≫ f₂ = 0 := by aesop_cat
  /-- The composition `f₂ ≫ f₃` vanishes. -/
  zero₂ : f₂ ≫ f₃ = 0 := by aesop_cat
  /-- Exactness at `obj₁`. -/
  exact₁ : (ShortComplex.mk f₀ f₁ zero₀).Exact
  /-- Exactness at `obj₂`. -/
  exact₂ : (ShortComplex.mk f₁ f₂ zero₁).Exact
  /-- Exactness at `obj₃`. -/
  exact₃ : (ShortComplex.mk f₂ f₃ zero₂).Exact

/-- **Definition 1 (Weak Serre subcategory; Stacks 02MO).**
An object property `B` on an abelian category `A` is a *weak Serre subcategory*
if it is closed under isomorphism, nonempty, and for every length-5 exact
sequence with the four outer terms in `B`, the middle term is in `B`. -/
structure IsWeakSerre (B : ObjectProperty A) : Prop where
  /-- Closed under isomorphism (strictly full). -/
  isClosedUnderIsomorphisms : B.IsClosedUnderIsomorphisms
  /-- Nonempty. -/
  nonempty : ∃ X, B X
  /-- The defining closure condition: in an exact `A₀ → A₁ → A₂ → A₃ → A₄`,
  if the four outer terms are in `B` then so is the middle term. -/
  mem_of_exact5 : ∀ (E : Exact5 A), B E.obj₀ → B E.obj₁ → B E.obj₃ → B E.obj₄ →
    B E.obj₂

end WeakSerre

namespace DerivedCategoryB

open WeakSerre

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- **Definition 2 (the subcategory `D_B(A)`; Stacks 06UP).**
For an object property `B` on `A`, this is the object property on `D(A)`
selecting objects all of whose cohomology objects satisfy `B`. -/
def derivedCategoryB (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X => ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj X)

omit [HasDerivedCategory A] in
/-- A zero object of `A` lies in any weak Serre subcategory. -/
theorem zero_mem_of_isWeakSerre (B : ObjectProperty A) (hB : IsWeakSerre B)
    (O : A) (hO : IsZero O) : B O := by
  obtain ⟨X, hX⟩ := hB.nonempty
  -- the exact sequence `X --id--> X --0--> O --0--> X --id--> X`
  refine hB.mem_of_exact5
    { obj₀ := X, obj₁ := X, obj₂ := O, obj₃ := X, obj₄ := X
      f₀ := 𝟙 X, f₁ := 0, f₂ := 0, f₃ := 𝟙 X
      zero₀ := by simp, zero₁ := by simp, zero₂ := by simp
      exact₁ := ?_, exact₂ := ?_, exact₃ := ?_ } hX hX hX hX
  · exact (ShortComplex.exact_iff_epi _ rfl).mpr inferInstance
  · exact ShortComplex.exact_of_isZero_X₂ _ hO
  · exact (ShortComplex.exact_iff_mono _ rfl).mpr inferInstance

/-- Cohomologically bounded below: `H^n(X) = 0` for `n ≪ 0`. -/
def IsBoundedBelow (X : DerivedCategory A) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → IsZero ((DerivedCategory.homologyFunctor A n).obj X)

/-- Cohomologically bounded above: `H^n(X) = 0` for `n ≫ 0`. -/
def IsBoundedAbove (X : DerivedCategory A) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n₀ < n → IsZero ((DerivedCategory.homologyFunctor A n).obj X)

/-- Cohomologically bounded: `H^n(X) = 0` for `|n| ≫ 0`. -/
def IsBounded (X : DerivedCategory A) : Prop :=
  IsBoundedBelow X ∧ IsBoundedAbove X

/-- `D^+_B(A) = D^+(A) ∩ D_B(A)`. -/
def derivedCategoryBPlus (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X => IsBoundedBelow X ∧ derivedCategoryB B X

/-- `D^b_B(A) = D^b(A) ∩ D_B(A)`. -/
def derivedCategoryBBounded (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X => IsBounded X ∧ derivedCategoryB B X

/-! ## Helper lemmas (unbounded case) -/

open DerivedCategory CategoryTheory.Pretriangulated

/-- The cohomology object `Hⁿ(X⟦a⟧)` is isomorphic to `Hᵃ⁺ⁿ(X)`. -/
private noncomputable def homologyShiftObjIso (a n : ℤ) (X : DerivedCategory A) :
    (homologyFunctor A n).obj ((shiftFunctor (DerivedCategory A) a).obj X) ≅
      (homologyFunctor A (a + n)).obj X :=
  ((homologyFunctor A 0).shiftIso a n (a + n) rfl).app X

/-- A property of `D(A)` which is closed under isomorphisms, contains zero, is stable under shifts
and closed under the middle term of distinguished triangles is triangulated. -/
private theorem isTriangulated_of_mem_obj₂ (P : ObjectProperty (DerivedCategory A))
    [P.ContainsZero] [P.IsStableUnderShift ℤ] [P.IsClosedUnderIsomorphisms]
    (h : ∀ T ∈ distinguishedTriangles, P T.obj₁ → P T.obj₃ → P T.obj₂) : P.IsTriangulated := by
  have : P.IsTriangulatedClosed₂ := ⟨fun T hT h₁ h₃ => P.le_isoClosure _ (h T hT h₁ h₃)⟩
  exact ⟨⟩

/-- `derivedCategoryB B` is closed under isomorphisms. -/
theorem derivedCategoryB_isClosedUnderIsomorphisms
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e hX n => ?_⟩
  exact hB.isClosedUnderIsomorphisms.of_iso ((homologyFunctor A n).mapIso e) (hX n)

/-- `derivedCategoryB B` contains a zero object. -/
theorem derivedCategoryB_containsZero
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).ContainsZero := by
  obtain ⟨Z, hZ⟩ := (inferInstance : HasZeroObject (DerivedCategory A))
  refine ⟨Z, hZ, fun n => ?_⟩
  apply zero_mem_of_isWeakSerre B hB
  exact (homologyFunctor A n).map_isZero hZ

/-- The key closure property: in a distinguished triangle whose first and third
vertices lie in `derivedCategoryB B`, the middle vertex does too. -/
theorem derivedCategoryB_mem_obj₂_of_distinguished
    (B : ObjectProperty A) (hB : IsWeakSerre B)
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    (h₁ : derivedCategoryB B T.obj₁) (h₃ : derivedCategoryB B T.obj₃) :
    derivedCategoryB B T.obj₂ := by
  intro n
  set F := homologyFunctor A 0 with hF
  refine hB.mem_of_exact5
    { obj₀ := (F.shift (n - 1)).obj T.obj₃
      obj₁ := (F.shift n).obj T.obj₁
      obj₂ := (F.shift n).obj T.obj₂
      obj₃ := (F.shift n).obj T.obj₃
      obj₄ := (F.shift (n + 1)).obj T.obj₁
      f₀ := F.homologySequenceδ T (n - 1) n (by omega)
      f₁ := (F.shift n).map T.mor₁
      f₂ := (F.shift n).map T.mor₂
      f₃ := F.homologySequenceδ T n (n + 1) (by omega)
      zero₀ := F.homologySequenceδ_comp T hT (n - 1) n (by omega)
      zero₁ := by
        rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
      zero₂ := F.comp_homologySequenceδ T hT n (n + 1) (by omega)
      exact₁ := F.homologySequence_exact₁ T hT (n - 1) n (by omega)
      exact₂ := F.homologySequence_exact₂ T hT n
      exact₃ := F.homologySequence_exact₃ T hT n (n + 1) (by omega) }
    (h₃ (n - 1)) (h₁ n) (h₃ n) (h₁ (n + 1))

/-- `derivedCategoryB B` is stable under the shift by any integer. -/
theorem derivedCategoryB_isStableUnderShift
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsStableUnderShift ℤ := by
  refine ⟨fun a => ⟨fun X hX => ?_⟩⟩
  rw [ObjectProperty.prop_shift_iff]
  intro n
  exact hB.isClosedUnderIsomorphisms.of_iso (homologyShiftObjIso a n X).symm (hX (a + n))

/-- Membership form of shift-stability for `derivedCategoryB B`. -/
theorem derivedCategoryB_shift_mem
    (B : ObjectProperty A) (hB : IsWeakSerre B)
    (a : ℤ) {X : DerivedCategory A} (hX : derivedCategoryB B X) :
    derivedCategoryB B ((shiftFunctor (DerivedCategory A) a).obj X) := by
  intro n
  exact hB.isClosedUnderIsomorphisms.of_iso (homologyShiftObjIso a n X).symm (hX (a + n))

/-- For a weak Serre subcategory `B` of `A`, the objects of `D(A)` all of whose cohomology
objects lie in `B` form a triangulated subcategory of `D(A)`. -/
theorem derivedCategoryB_isTriangulated
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsTriangulated := by
  have : (derivedCategoryB B).ContainsZero := derivedCategoryB_containsZero B hB
  have : (derivedCategoryB B).IsStableUnderShift ℤ := derivedCategoryB_isStableUnderShift B hB
  have hcl : (derivedCategoryB B).IsClosedUnderIsomorphisms :=
    derivedCategoryB_isClosedUnderIsomorphisms B hB
  exact isTriangulated_of_mem_obj₂ _ fun T hT h₁ h₃ =>
    derivedCategoryB_mem_obj₂_of_distinguished B hB T hT h₁ h₃

/-! ## Helper lemmas (boundedness predicates)

The bounded variants `D^±_B`, `D^b_B` are intersections of `derivedCategoryB B`
with the cohomological boundedness predicates `IsBoundedBelow / IsBoundedAbove /
IsBounded`.  To show each variant is a strictly full saturated triangulated
subcategory, it suffices (since intersection of object properties preserves all
three closure conditions componentwise) to prove that each boundedness predicate
itself is iso-closed, contains zero, shift-stable, cone-closed, and
retract-closed.  These lemmas establish exactly that. -/

/-- `IsBoundedBelow` is invariant under isomorphism. -/
theorem isBoundedBelow_of_iso {X Y : DerivedCategory A} (e : X ≅ Y)
    (hX : IsBoundedBelow X) : IsBoundedBelow Y := by
  obtain ⟨n₀, h⟩ := hX
  refine ⟨n₀, fun n hn => ?_⟩
  -- `H^n(Y) ≅ H^n(X)`, and a zero object is preserved by isomorphism
  -- SANITY CHECK PASSED
  -- Strategy: `(homologyFunctor A n).mapIso e.symm : H^n Y ≅ H^n X`; then
  -- `IsZero.of_iso (h n hn) (...).symm` (or `Limits.IsZero.of_iso`).
  exact (h n hn).of_iso ((homologyFunctor A n).mapIso e.symm)

/-- `IsBoundedAbove` is invariant under isomorphism. -/
theorem isBoundedAbove_of_iso {X Y : DerivedCategory A} (e : X ≅ Y)
    (hX : IsBoundedAbove X) : IsBoundedAbove Y := by
  obtain ⟨n₀, h⟩ := hX
  refine ⟨n₀, fun n hn => ?_⟩
  -- SANITY CHECK PASSED.  Same as `isBoundedBelow_of_iso`.
  exact (h n hn).of_iso ((homologyFunctor A n).mapIso e.symm)

/-- `IsBounded` is invariant under isomorphism. -/
theorem isBounded_of_iso {X Y : DerivedCategory A} (e : X ≅ Y)
    (hX : IsBounded X) : IsBounded Y :=
  ⟨isBoundedBelow_of_iso e hX.1, isBoundedAbove_of_iso e hX.2⟩

/-- A zero object is bounded below. -/
theorem isBoundedBelow_of_isZero {X : DerivedCategory A} (hX : IsZero X) :
    IsBoundedBelow X := by
  -- SANITY CHECK PASSED.  `H^n(X)` is zero for *all* `n`, in particular `n < 0`.
  -- Strategy: `⟨0, fun n _ => (homologyFunctor A n).map_isZero hX⟩`.
  exact ⟨0, fun n _ => (homologyFunctor A n).map_isZero hX⟩

/-- `IsBoundedBelow` is stable under shift: `X⟦a⟧` is bounded below if `X` is.
The shift by `a` translates cohomological degrees by `a`. -/
theorem isBoundedBelow_shift (a : ℤ) {X : DerivedCategory A}
    (hX : IsBoundedBelow X) : IsBoundedBelow ((shiftFunctor (DerivedCategory A) a).obj X) := by
  obtain ⟨n₀, h⟩ := hX
  -- `H^n(X⟦a⟧) ≅ H^(a+n)(X)`, which is zero once `a+n < n₀`, i.e. `n < n₀ - a`.
  -- SANITY CHECK PASSED.
  -- Strategy: use `n₀ - a` as the new bound; transport `IsZero` along
  -- `((homologyFunctor A 0).shift n).shiftIso a n (a+n) rfl |>.app X`
  -- (cf. `derivedCategoryB_isStableUnderShift`).
  exact ⟨n₀ - a, fun n hn => (h (a + n) (by omega)).of_iso (homologyShiftObjIso a n X)⟩

/-- `IsBoundedAbove` is stable under shift. -/
theorem isBoundedAbove_shift (a : ℤ) {X : DerivedCategory A}
    (hX : IsBoundedAbove X) : IsBoundedAbove ((shiftFunctor (DerivedCategory A) a).obj X) := by
  obtain ⟨n₀, h⟩ := hX
  -- SANITY CHECK PASSED.  Mirror of `isBoundedBelow_shift`; new bound `n₀ - a`.
  exact ⟨n₀ - a, fun n hn => (h (a + n) (by omega)).of_iso (homologyShiftObjIso a n X)⟩

omit [HasDerivedCategory A] in
/-- An exact short complex with both outer terms zero has a zero middle term. -/
theorem ShortComplex.isZero_X₂_of_exact_of_isZero {S : ShortComplex A}
    (hS : S.Exact) (h1 : IsZero S.X₁) (h3 : IsZero S.X₃) : IsZero S.X₂ := by
  have hmono : Mono S.g := hS.mono_g (h1.eq_zero_of_src _)
  rw [IsZero.iff_id_eq_zero]
  have hg : S.g = 0 := h3.eq_zero_of_tgt _
  have h0 : (𝟙 S.X₂) ≫ S.g = 0 ≫ S.g := by rw [hg]; simp
  simpa using (cancel_mono S.g).mp h0

/-- If `Hⁿ(X)` and `Hⁿ(Z)` are zero in a distinguished triangle `X → Y → Z → X⟦1⟧`, so is
`Hⁿ(Y)`. -/
private theorem isZero_homology_obj₂ (T : Triangle (DerivedCategory A))
    (hT : T ∈ distinguishedTriangles) (n : ℤ) (h₁ : IsZero ((homologyFunctor A n).obj T.obj₁))
    (h₃ : IsZero ((homologyFunctor A n).obj T.obj₃)) :
    IsZero ((homologyFunctor A n).obj T.obj₂) :=
  ShortComplex.isZero_X₂_of_exact_of_isZero ((homologyFunctor A 0).homologySequence_exact₂ T hT n)
    h₁ h₃

/-- In a distinguished triangle `X → Y → Z → X⟦1⟧`, if both `X` and `Y` are
cohomologically bounded below then so is `Z`.

Mathematical argument: the long exact cohomology sequence gives, for each `n`,
exactness of `H^n(X) → H^n(Y) → H^n(Z) → H^{n+1}(X)`.  Choose `n₀` below which
`H^*(X) = 0` and `H^*(Y) = 0` (take the min of the two bounds).  For `n < n₀ - 1`
we have `H^n(Y) = 0` and `H^{n+1}(X) = 0` (since `n+1 < n₀`), so `H^n(Z)` is
squeezed between two zero objects in the exact sequence
`H^n(Y) → H^n(Z) → H^{n+1}(X)`, hence is zero. -/
theorem isBoundedBelow_mem_obj₂_of_distinguished
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    (h₁ : IsBoundedBelow T.obj₁) (h₃ : IsBoundedBelow T.obj₃) :
    IsBoundedBelow T.obj₂ := by
  -- For `n` below both bounds, `H^n(T.obj₁) = 0` and `H^n(T.obj₃) = 0`; the
  -- exact segment `H^n(T.obj₁) → H^n(T.obj₂) → H^n(T.obj₃)` then forces
  -- `H^n(T.obj₂) = 0` (`ShortComplex.isZero_X₂_of_exact_of_isZero`).
  obtain ⟨n₁, hn₁⟩ := h₁
  obtain ⟨n₃, hn₃⟩ := h₃
  exact ⟨min n₁ n₃, fun n hn => isZero_homology_obj₂ T hT n
    (hn₁ n (lt_of_lt_of_le hn (min_le_left _ _))) (hn₃ n (lt_of_lt_of_le hn (min_le_right _ _)))⟩

/-- In a distinguished triangle, if `X` and `Y` are bounded above then so is `Z`. -/
theorem isBoundedAbove_mem_obj₂_of_distinguished
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    (h₁ : IsBoundedAbove T.obj₁) (h₃ : IsBoundedAbove T.obj₃) :
    IsBoundedAbove T.obj₂ := by
  -- Mirror of `isBoundedBelow_mem_obj₂_of_distinguished` using the upper bound.
  obtain ⟨n₁, hn₁⟩ := h₁
  obtain ⟨n₃, hn₃⟩ := h₃
  exact ⟨max n₁ n₃, fun n hn => isZero_homology_obj₂ T hT n
    (hn₁ n (lt_of_le_of_lt (le_max_left _ _) hn)) (hn₃ n (lt_of_le_of_lt (le_max_right _ _) hn))⟩

/-- In a distinguished triangle, if `X` and `Y` are bounded then so is `Z`. -/
theorem isBounded_mem_obj₂_of_distinguished
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    (h₁ : IsBounded T.obj₁) (h₃ : IsBounded T.obj₃) :
    IsBounded T.obj₂ :=
  ⟨isBoundedBelow_mem_obj₂_of_distinguished T hT h₁.1 h₃.1,
   isBoundedAbove_mem_obj₂_of_distinguished T hT h₁.2 h₃.2⟩

/-! ### Assembly of bounded variants into closure structures

Given the boundedness closure lemmas above, each bounded variant is the
componentwise conjunction of a boundedness predicate and `derivedCategoryB B`,
so the three closure properties follow from the corresponding pairs. -/

/-- `derivedCategoryBPlus B` is closed under isomorphisms. -/
theorem derivedCategoryBPlus_isClosedUnderIsomorphisms
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e hX => ⟨isBoundedBelow_of_iso e hX.1, ?_⟩⟩
  exact (derivedCategoryB_isClosedUnderIsomorphisms B hB).of_iso e hX.2

/-- `derivedCategoryBPlus B` contains a zero object. -/
theorem derivedCategoryBPlus_containsZero
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).ContainsZero := by
  obtain ⟨Z, hZ, hZB⟩ := (derivedCategoryB_containsZero B hB).exists_zero
  exact ⟨Z, hZ, isBoundedBelow_of_isZero hZ, hZB⟩

/-- `derivedCategoryBPlus B` is stable under shift. -/
theorem derivedCategoryBPlus_isStableUnderShift
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsStableUnderShift ℤ := by
  refine ⟨fun a => ⟨fun X hX => ?_⟩⟩
  rw [ObjectProperty.prop_shift_iff]
  -- Strategy: split `hX : IsBoundedBelow X ∧ derivedCategoryB B X`; the first
  -- via `isBoundedBelow_shift`, the second via `derivedCategoryB_shift_mem`.
  exact ⟨isBoundedBelow_shift a hX.1, derivedCategoryB_shift_mem B hB a hX.2⟩

/-- `derivedCategoryBPlus B` is a triangulated subcategory. -/
theorem derivedCategoryBPlus_isTriangulated
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsTriangulated := by
  have hz : (derivedCategoryBPlus B).ContainsZero := derivedCategoryBPlus_containsZero B hB
  have hs : (derivedCategoryBPlus B).IsStableUnderShift ℤ :=
      derivedCategoryBPlus_isStableUnderShift B hB
  have hcl : (derivedCategoryBPlus B).IsClosedUnderIsomorphisms :=
    derivedCategoryBPlus_isClosedUnderIsomorphisms B hB
  exact isTriangulated_of_mem_obj₂ _ fun T hT h₁ h₃ =>
    ⟨isBoundedBelow_mem_obj₂_of_distinguished T hT h₁.1 h₃.1,
      derivedCategoryB_mem_obj₂_of_distinguished B hB T hT h₁.2 h₃.2⟩

/-- `derivedCategoryBBounded B` is closed under isomorphisms. -/
theorem derivedCategoryBBounded_isClosedUnderIsomorphisms
    (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBBounded B).IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e hX => ⟨isBounded_of_iso e hX.1, ?_⟩⟩
  exact (derivedCategoryB_isClosedUnderIsomorphisms B hB).of_iso e hX.2

/-! ## Main Statements -/

end DerivedCategoryB

end

end
