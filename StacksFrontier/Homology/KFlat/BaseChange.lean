module

public import StacksFrontier.Algebra.Homology.KFlat

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

-- needed below: the cofan index `⟨(q, pp), h⟩` identifies `q + pp = i` with
-- `(q, pp) ∈ p ⁻¹' {i}`, a defeq the default transparency setting rejects
set_option backward.isDefEq.respectTransparency false

/-!
# Base change of K-flat complexes

This formalizes Stacks Project Lemma 15.60.3 (tag 06Y1), in the section
"Derived tensor product" (Section 15.60, tag 06XY).

Throughout, `R` denotes a commutative ring, complexes are cochain complexes of
`R`-modules indexed by the integers (with differentials raising degree by one),
and the tensor product is the tensor product of `R`-modules.

## Main Definitions

- An *acyclic* complex `M` is one all of whose cohomology modules vanish, i.e.
  `H^n(M) = ker(d^n) / im(d^{n-1}) = 0` for every integer `n`.

- The *total complex* `Tot(M ⊗_R K)` of a tensor product of two complexes is the
  complex whose degree-`n` term is `⨁_{p+q=n} M^p ⊗_R K^q`, with the standard
  Koszul-sign differential `d(x ⊗ y) = d_M(x) ⊗ y + (-1)^p x ⊗ d_K(y)`.

- A complex `K` of `R`-modules is *K-flat* (Stacks Definition 15.60.1, tag 06XZ)
  if for every acyclic complex `M` of `R`-modules the total complex `Tot(M ⊗_R K)`
  is acyclic.

- *Base change* of a complex `K` along a ring map `φ : R → R'` is the complex
  `K ⊗_R R'` of `R'`-modules with terms `K^n ⊗_R R'` and differentials
  `d ⊗ id_{R'}`, where `R'` is an `R`-module via `φ`.

## Main Statement

If `φ : R → R'` is a ring map and `K` is a K-flat complex of `R`-modules, then
`K ⊗_R R'` is a K-flat complex of `R'`-modules.
-/

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

/-!
## Implementation notes: the formalization choices

We model complexes of `R`-modules as `CochainComplex (ModuleCat R) ℤ`, i.e.
`HomologicalComplex (ModuleCat R) (ComplexShape.up ℤ)`. This category carries a
`MonoidalCategory` instance whose tensor product `K ⊗ L` is *exactly* the total
complex of the tensor product double complex `⨁_{p+q=n} K^p ⊗_R L^q` with the
standard Koszul sign convention. Hence the Mathlib monoidal product `M ⊗ K`
realizes `Tot(M ⊗_R K)` of Definition 2.

`HomologicalComplex.Acyclic K` is defined as `∀ i, K.ExactAt i`, where `ExactAt`
says the short complex around degree `i` is exact; this is exactly the vanishing
of all cohomology, i.e. Definition 1.

Base change of complexes is the functor obtained by applying the (strong
monoidal) extension-of-scalars functor `ModuleCat.extendScalars φ`, which sends
an `R`-module `M` to `R' ⊗_R M`, degreewise to a complex via
`Functor.mapHomologicalComplex`.
-/

variable {R R' : Type u} [CommRing R] [CommRing R']

/-! ### Proof ingredients

The proof of `kFlat_baseChange` follows the Stacks Project. For an acyclic complex `L` of
`R'`-modules we use:

* **(C) `HomologicalComplex.Acyclic.of_iso`** — acyclicity transports along an
  isomorphism of cochain complexes.

* **(B) `CochainComplex.restrictScalars_acyclic_iff`** — restriction of scalars
  along `φ` neither creates nor destroys acyclicity, because `restrictScalars φ`
  is the identity on underlying abelian groups and on the differentials.

* **(A) `baseChangeTensorIso`** — the natural isomorphism (*) of the Stacks
  proof, transported to the level of `R`-complexes:

      (restrict φ) (L ⊗_{R'} (K ⊗_R R'))  ≅  (restrict φ) L ⊗_R K.

  This is the total complex of the degreewise base-change isomorphism
  `(L^q ⊗_{R'} (K^p ⊗_R R')) ≅ (L^q ⊗_R K^p)`, i.e. the projection / change-of-
  rings formula `(R' ⊗_R K^p) ⊗_{R'} L^q ≅ K^p ⊗_R L^q`, which is the engine
  provided by strong monoidality of `ModuleCat.extendScalars φ`.

Ingredients (B) and (C), together with the change-of-rings functors
`CochainComplex.extendScalars` (base change `K ↦ K ⊗_R R'`) and
`CochainComplex.restrictScalars`, and the predicate `CochainComplex.KFlat`
itself, are supplied by `StacksFrontier.Algebra.Homology.KFlat`. Only ingredient (A)
is built here, and with it the proof is the four-line wiring in
`kFlat_baseChange`. -/

/-! ### Ingredient A: the natural isomorphism (*)

For any complex `L` of `R'`-modules and complex `K` of `R`-modules there is a
natural isomorphism of cochain complexes of `R`-modules

    (restrict φ) (L ⊗_{R'} (K ⊗_R R'))  ≅  (restrict φ) L ⊗_R K.

This is the formalization of the Stacks isomorphism
`(K ⊗_R R') ⊗_{R'} L ≅ K ⊗_R L`, read after
restriction of scalars so that both sides are `R`-complexes (which is what the
final transport step needs).

Ingredient A is decomposed below into three sub-ingredients A1, A2, A3; the iso
`baseChangeTensorIso` is then assembled from them via `Hom.isoOfComponents`.
Degreewise this is the base-change / projection-formula isomorphism
`(L^q ⊗_{R'} (K^p ⊗_R R')) ≅ (L^q ⊗_R K^p)` of `R`-modules, equivalently
`(R' ⊗_R K^p) ⊗_{R'} L^q ≅ K^p ⊗_R L^q`. The engine is the strong-monoidal
structure on `ModuleCat.extendScalars φ` (`instMonoidalExtendScalars`), together
with the extension/restriction adjunction. -/

/-- **Sub-ingredient A1.** The degreewise projection-formula / change-of-rings
isomorphism of `R`-modules `ρ(V ⊗_{R'} (R' ⊗_R W)) ≅ ρ(V) ⊗_R W`, where
`ρ = restrictScalars φ` and `R' ⊗_R W = extendScalars φ W`. On pure tensors it
sends `v ⊗ (r' ⊗ w)` to `(r' • v) ⊗ w`. -/
noncomputable def projectionFormulaIso (φ : R →+* R') (V : ModuleCat R') (W : ModuleCat R) :
    (ModuleCat.restrictScalars φ).obj (V ⊗ (ModuleCat.extendScalars φ).obj W)
      ≅ (ModuleCat.restrictScalars φ).obj V ⊗ W :=
  letI : Algebra R R' := φ.toAlgebra
  letI : Module R V := ((ModuleCat.restrictScalars φ).obj V).isModule
  letI : IsScalarTower R R' V := .of_algebraMap_smul fun _ _ => rfl
  LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R R' R' V W).restrictScalars R)

/-- The action of `(projectionFormulaIso φ V W).hom` on a pure tensor `v ⊗ (r' ⊗ w)`:
it sends it to `(r' • v) ⊗ w`, matching the informal description of the projection formula. -/
theorem projectionFormulaIso_hom_tmul (φ : R →+* R') (V : ModuleCat R') (W : ModuleCat R)
    (v : V) (r' : R') (w : W) :
    (ModuleCat.Hom.hom (projectionFormulaIso φ V W).hom)
        (v ⊗ₜ[R'] ((r' : ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R'))) ⊗ₜ[R] w))
      = (letI : Module R V := ((ModuleCat.restrictScalars φ).obj V).isModule; (r' • v) ⊗ₜ[R] w) :=
  rfl

/-- **Naturality of `projectionFormulaIso` in `V`** (the `L`-direction). For an `R'`-linear
map `f : V ⟶ V'`, the projection-formula iso intertwines `restrict (f ▷ EW)` and `(restrict f) ▷
W`. -/
theorem projectionFormulaIso_natural_left (φ : R →+* R') {V V' : ModuleCat R'} (W : ModuleCat R)
    (f : V ⟶ V') :
    (ModuleCat.restrictScalars φ).map (f ▷ (ModuleCat.extendScalars φ).obj W)
        ≫ (projectionFormulaIso φ V' W).hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars φ).map f ▷ W) := by
  apply ModuleCat.hom_ext
  ext x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul r' w =>
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.restrictScalars.map_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
        projectionFormulaIso_hom_tmul, projectionFormulaIso_hom_tmul,
        ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.restrictScalars.map_apply,
        map_smul]

/-! ### Main statement -/
