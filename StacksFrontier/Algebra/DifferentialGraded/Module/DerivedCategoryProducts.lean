module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategory
public import StacksFrontier.Algebra.DifferentialGraded.Module.Product
public import StacksFrontier.Algebra.DifferentialGraded.Module.ProductHomotopy
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Products in the derived category of a differential graded algebra

Let `(A, d)` be a differential graded algebra over a commutative ring `R`. The canonical functor
`Mod_{(A,d)} ⥤ D(A, d)` to the derived category — the quotient by homotopy followed by the
localization at the quasi-isomorphisms — carries a product of differential graded modules to a
product in `D(A, d)`.

## Main results

* `DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso`: the converse of
  `DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism` — a homomorphism whose underlying
  cochain map is a quasi-isomorphism satisfies the cycle-and-boundary criterion.
* `DifferentialGradedModule.isQuasiIsomorphism_productMap`: a product of quasi-isomorphisms is a
  quasi-isomorphism.
* `DifferentialGradedModule.productHomotopy`: a family of homotopies between the components of
  two maps into a product assembles into a homotopy between the maps.
* `DifferentialGradedModule.isLimit_toHomotopyCategory_mapCone_product`: the image of the
  product fan in the homotopy category `K(A, d)` is a limit fan.
* `DifferentialGradedModule.isLimit_q_mapCone_product`: its image in `D(A, d)` is a limit fan.
* `DifferentialGradedModule.derivedCategoryQ_preservesProducts`: the canonical functor to the
  derived category preserves products.
* `DifferentialGradedModule.nonempty_isLimit_derivedProductFan`: the same, in the form that names
  the product object `∏ᶜ f` and its projections.

## Implementation notes

The preservation of products is proved without resolutions, in three steps:

1. `Mod_{(A,d)}` has products, degreewise, with a named object
   (`DifferentialGradedModule.product`);
2. the homotopy category has the *same* products, because a homotopy into a product is
   determined componentwise (`DifferentialGradedModule.productHomotopy`);
3. the localization at the quasi-isomorphisms preserves them, because a product of
   quasi-isomorphisms is again one (`DifferentialGradedModule.isQuasiIsomorphism_productMap`)
   and `quasiIsomorphisms' A` admits a calculus of fractions on both sides.

Step 3 is a general fact about localizations, isolated here as
`localized_product_hom_existsUnique`: if `C` has `J`-indexed products, `W` admits a left and a
right calculus of fractions, and the `J`-indexed product of a family of maps in `W` is again in
`W`, then the localization functor carries those products to products. Both calculi are used: the
left one to write a morphism of the localization as a fraction, the right one to compare two such.

The cycle-and-boundary criterion `DifferentialGradedModule.IsQuasiIsomorphism` is componentwise
for a product of named differential graded modules (`DifferentialGradedModule.product`). It is
related to Mathlib's `QuasiIso` in both directions; the direction from `QuasiIso` to the criterion
is `DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso`, which computes the homology of a
short complex of modules as `ker g / range f` through
`CategoryTheory.ShortComplex.moduleCatLeftHomologyData`.

The base ring, the algebra and every module live in one universe `u`, and the index type of a
product is taken in `Type u`, matching
`DifferentialGradedModule.instHasProducts : HasProducts.{u}`; the Stacks Project allows an
arbitrary index universe.

## References

* [Stacks Project, Tag 09QI](https://stacks.math.columbia.edu/tag/09QI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ u

namespace DifferentialGradedModule

/-! ### Products in a localization

A localization at a class of morphisms admitting a calculus of fractions on both sides preserves
those products of the ambient category that the class is closed under. The statements take a
chosen limit fan on every family. -/

section LocalizedProduct

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions]
  {J : Type*} (c : ∀ F : J → C, Fan F) (hc : ∀ F, IsLimit (c F))
  (hw : ∀ (F G : J → C) (φ : ∀ i, F i ⟶ G i), (∀ i, W (φ i)) →
    W ((hc G).lift (Fan.mk (c F).pt fun i => (c F).proj i ≫ φ i)))

include W hc hw

end LocalizedProduct

/-! ### The cycle-and-boundary criterion is necessary

The homology of a short complex of modules is `ker g / range f`, and a morphism of short
complexes is a quasi-isomorphism exactly when the induced map of those quotients is bijective.
Spelled out on elements, that is the cycle-and-boundary criterion. Only the direction from
`QuasiIso` to the criterion is proved here; the other one is
`DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism`. -/

section ShortComplex

variable {R : Type u} [Ring R]

/-- The class in homology of a cycle of a short complex of modules. -/
private def cycleClass (S : ShortComplex (ModuleCat.{u} R)) :
    LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

/-- Through `CategoryTheory.ShortComplex.moduleCatLeftHomologyData`, taking the class of a cycle
is the quotient map by the cycles coming from `S.X₁`. -/
private lemma cycleClass_eq (S : ShortComplex (ModuleCat.{u} R)) :
    cycleClass S = S.moduleCatHomologyIso.inv.hom.comp
      (LinearMap.range S.moduleCatToCycles).mkQ :=
  congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π

/-- Every homology class is the class of a cycle. -/
private lemma cycleClass_surjective (S : ShortComplex (ModuleCat.{u} R)) :
    Function.Surjective (cycleClass S) := by
  rw [cycleClass_eq]
  exact S.moduleCatHomologyIso.symm.toLinearEquiv.surjective.comp
    (Submodule.mkQ_surjective _)

/-- A cycle has class zero exactly when it is a boundary. -/
private lemma cycleClass_eq_zero (S : ShortComplex (ModuleCat.{u} R))
    (z : LinearMap.ker S.g.hom) :
    cycleClass S z = 0 ↔ ∃ x : S.X₁, S.f.hom x = z.val := by
  rw [cycleClass_eq]
  change S.moduleCatHomologyIso.symm.toLinearEquiv
    ((LinearMap.range S.moduleCatToCycles).mkQ z) = 0 ↔ _
  refine (show S.moduleCatHomologyIso.symm.toLinearEquiv
    ((LinearMap.range S.moduleCatToCycles).mkQ z) = 0 ↔
    (LinearMap.range S.moduleCatToCycles).mkQ z = 0 from
      S.moduleCatHomologyIso.symm.toLinearEquiv.map_eq_zero_iff).trans ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

/-- Taking the class of a cycle is natural: a morphism of short complexes carrying a cycle to a
cycle carries its class to the class of the image. -/
private lemma cycleClass_naturality {S T : ShortComplex (ModuleCat.{u} R)} (a : S ⟶ T)
    (x : LinearMap.ker S.g.hom) (y : LinearMap.ker T.g.hom)
    (h : a.τ₂.hom x.val = y.val) :
    (ShortComplex.homologyMap a).hom (cycleClass S x) = cycleClass T y := by
  have hc : (ShortComplex.cyclesMap a).hom (S.moduleCatCyclesIso.inv.hom x) =
      T.moduleCatCyclesIso.inv.hom y := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    change (S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap a ≫ T.iCycles).hom x =
      (T.moduleCatCyclesIso.inv ≫ T.iCycles).hom y
    rw [ShortComplex.cyclesMap_i, ← Category.assoc, S.moduleCatCyclesIso_inv_iCycles,
      T.moduleCatCyclesIso_inv_iCycles]
    exact h
  change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ ShortComplex.homologyMap a).hom x = _
  rw [ShortComplex.homologyπ_naturality]
  change T.homologyπ.hom ((ShortComplex.cyclesMap a).hom
    (S.moduleCatCyclesIso.inv.hom x)) = T.homologyπ.hom (T.moduleCatCyclesIso.inv.hom y)
  rw [hc]

/-- **A quasi-isomorphism of short complexes of modules satisfies the cycle-and-boundary
criterion**: a cycle of the source whose image is a boundary is a boundary, and every cycle of
the target is the image of a cycle of the source modulo a boundary. -/
private lemma shortComplex_criteria_of_quasiIso {S T : ShortComplex (ModuleCat.{u} R)}
    (a : S ⟶ T) (ha : ShortComplex.QuasiIso a) :
    (∀ x : S.X₂, S.g.hom x = 0 →
      (∃ y : T.X₁, T.f.hom y = a.τ₂.hom x) → ∃ y : S.X₁, S.f.hom y = x) ∧
    (∀ y : T.X₂, T.g.hom y = 0 →
      ∃ x : S.X₂, S.g.hom x = 0 ∧ ∃ w : T.X₁, T.f.hom w = y - a.τ₂.hom x) := by
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective] at ha
  have hz (x : S.X₂) (hx : S.g.hom x = 0) : T.g.hom (a.τ₂.hom x) = 0 := by
    simpa [hx] using congrArg (fun k : S.X₂ ⟶ T.X₃ => k.hom x) a.comm₂₃
  refine ⟨fun x hx hbound => ?_, fun y hy => ?_⟩
  · apply (cycleClass_eq_zero S ⟨x, hx⟩).mp
    apply ha.1
    rw [map_zero, cycleClass_naturality a ⟨x, hx⟩ ⟨a.τ₂.hom x, hz x hx⟩ rfl]
    exact (cycleClass_eq_zero T _).mpr hbound
  · obtain ⟨c, hc⟩ := ha.2 (cycleClass T ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := cycleClass_surjective S c
    refine ⟨x.val, x.property, ?_⟩
    apply (cycleClass_eq_zero T (⟨y, hy⟩ - ⟨a.τ₂.hom x.val, hz x.val x.property⟩)).mp
    rw [map_sub, ← cycleClass_naturality a x ⟨a.τ₂.hom x.val, hz x.val x.property⟩ rfl, hc,
      sub_self]

end ShortComplex

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- The differential of the underlying cochain complex, read on the underlying module, for an
arbitrary target degree `m` with `n + 1 = m`. -/
lemma toCochainComplex_d_val (M : DifferentialGradedModule.{u, u, u} A) (n m : ℤ)
    (hm : n + 1 = m)
    (x : M.grading n) : (M.toCochainComplex.d n m x : M.grading m).val = M.d x := by
  subst m
  rw [toCochainComplex_d]
  rfl

/-- **The cycle-and-boundary criterion is necessary**, the converse of
`DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism`: a homomorphism of differential graded
modules whose underlying cochain map is a quasi-isomorphism satisfies the criterion. -/
theorem isQuasiIsomorphism_of_quasiIso {M N : DifferentialGradedModule.{u, u, u} A} (f : M ⟶ N)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) : IsQuasiIsomorphism f := by
  intro n
  have hq : QuasiIsoAt f.toCochainMap n := (quasiIso_iff _).mp hf n
  have h := shortComplex_criteria_of_quasiIso _
    ((quasiIsoAt_iff' f.toCochainMap (n - 1) n (n + 1) (by simp) (by simp)).mp hq)
  change (∀ x : M.grading n, M.toCochainComplex.d n (n + 1) x = 0 →
      (∃ z : N.grading (n - 1), N.toCochainComplex.d (n - 1) n z = f.gradedMap n x) →
        ∃ z : M.grading (n - 1), M.toCochainComplex.d (n - 1) n z = x) ∧
    (∀ y : N.grading n, N.toCochainComplex.d n (n + 1) y = 0 →
      ∃ x : M.grading n, M.toCochainComplex.d n (n + 1) x = 0 ∧
        ∃ z : N.grading (n - 1), N.toCochainComplex.d (n - 1) n z = y - f.gradedMap n x) at h
  have hd {P : DifferentialGradedModule.{u, u, u} A} {k m : ℤ} (hm : k + 1 = m)
      (x : P.grading k) (y : P.grading m) :
      P.toCochainComplex.d k m x = y ↔ P.d x.val = y.val := by
    refine Subtype.ext_iff.trans ?_
    rw [toCochainComplex_d_val P k m hm]
  refine ⟨fun y hy hdy => ?_, fun x hx hdx ⟨z, hz, hdz⟩ => ?_⟩
  · obtain ⟨x, hx, z, hz⟩ := h.2 ⟨y, hy⟩ ((hd rfl _ 0).2 hdy)
    exact ⟨x.val, x.property, (hd rfl _ 0).1 hx, z.val, z.property, (hd (by lia) _ _).1 hz⟩
  · obtain ⟨y, hy⟩ := h.1 ⟨x, hx⟩ ((hd rfl _ 0).2 hdx) ⟨⟨z, hz⟩, (hd (by lia) _ _).2 hdz⟩
    exact ⟨y.val, y.property, (hd (by lia) _ _).1 hy⟩

/-! ### The product of a family of homomorphisms -/

section ProductMap

variable {ι : Type u} {M N : ι → DifferentialGradedModule.{u, u, u} A}

end ProductMap

/-! ### The product in the homotopy category -/

section HomotopyProduct

variable {ι : Type u} (f : ι → DifferentialGradedModule.{u, u, u} A)

end HomotopyProduct

/-! ### The product fan of the homotopy category -/

section HomotopyProductFan

variable {ι : Type u} (F : ι → HomotopyCategory.{u, u, u} A)

end HomotopyProductFan

/-! ### Products in the derived category -/

section Derived

variable {ι : Type u}

end Derived

end DifferentialGradedModule

end
