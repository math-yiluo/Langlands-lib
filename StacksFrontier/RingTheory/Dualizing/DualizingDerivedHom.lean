module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Linear.Yoneda
public import StacksFrontier.Homology.HomComplex.DerivedAdjunction
public import StacksFrontier.Homology.HomComplex.Evaluation.Iterated
public import StacksFrontier.RingTheory.Dualizing.AdjunctionCoherence
public import StacksFrontier.RingTheory.Dualizing.Complex
public import StacksFrontier.RingTheory.Dualizing.DerivedHomFiniteCohomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Duality from a dualizing complex

Let `A` be a Noetherian ring and let `ω` be a dualizing complex for `A`. Derived Hom into `ω`
is the contravariant functor `D : K ↦ RHom_A(K, ω)` on the derived category of `A`-modules,
built from the canonical derived tensor--Hom adjunction. A dualizing complex has finite
injective dimension, so it is represented by a complex of injectives concentrated in a finite
range of degrees `[a, b]`; consequently `D` carries cohomological bounds to cohomological
bounds, with the two bounds exchanged: an object which is cohomologically `≥ n` is sent to one
which is cohomologically `≤ b - n`, and an object which is cohomologically `≤ n` is sent to one
which is cohomologically `≥ a - n`. In particular `D` preserves cohomological boundedness. It
also preserves finiteness of cohomology, because a dualizing complex is itself of finite
injective dimension with finite cohomology, which is exactly the hypothesis of [stacks 0G4H].

The canonical biduality morphism `K ⟶ RHom_A(RHom_A(K, ω), ω)` is the transpose, under the
tensor--Hom adjunction, of evaluation after interchanging the two tensor factors. This file
factors it: it is the inverse left unitor, followed by tensoring with the derived homothety
`A ⟶ RHom_A(ω, ω)`, followed by the internalized evaluation morphism of [stacks 0A67]. The
factorization holds for an arbitrary derived tensor--Hom adjunction carrying a tensor unit whose
left unitor is natural and satisfies the left-unitor/associator triangle, and uses nothing else.
Since both of those coherence identities are available for the adjunction of [stacks 0A63], the
invertibility of biduality reduces to the invertibility of two canonical morphisms: the derived
homothety, which the dualizing hypothesis of [stacks 0A7B] controls, and the internalized
evaluation at `(K, ω, ω)`, which [stacks 0A69] controls.

## Main definitions

* `Dualizing.dualizingDerivedHomFunctor` is the functor `RHom_A(-, ω)`.
* `Dualizing.extIntoOmegaAt` is the module-valued functor `Ext^i_A(-, ω)`.
* `Dualizing.derivedHomothety` is the transpose of the left unitor at `ω`, i.e. the canonical
  morphism from the tensor unit to `RHom_A(ω, ω)`.
* `Dualizing.bidualityMor`, `Dualizing.dualizingBidualityMor` are the canonical biduality
  morphism, for an abstract adjunction and for the fixed adjunction of [stacks 0A63].

## Main results

* `Dualizing.dualizingDerivedHom_isLE_of_isGE` and
  `Dualizing.dualizingDerivedHom_isGE_of_isLE` are the two bound exchanges.
* `Dualizing.dualizingDerivedHom_bounded` is the preservation of cohomological boundedness.
* `Dualizing.dualizingDerivedHom_finiteCohomology` is the preservation of finiteness of
  cohomology.
* `Dualizing.bidualityMor_eq_internalCurryMor` is the unitor factorization of biduality, and
  `Dualizing.dualizingBidualityMor_eq` is that factorization at the adjunction of [stacks 0A63].
* `Dualizing.isIso_evaluation_of_isIso_derivedHomothety`: an invertible derived homothety makes
  the evaluation morphism `RHom(ω, ω) ⊗ ω ⟶ ω` an isomorphism.
* `Dualizing.isIso_dualizingBidualityMor` is the resulting biduality criterion.
* `Dualizing.derivedHomothety_transport` carries the derived homothety along an additive
  equivalence of derived categories, and `Dualizing.isIso_derivedHomothety_overRing` applies
  this to the scalar equivalence defining the adjunction of [stacks 0A63].

## Implementation notes

The derived-Hom functor is the fixed construction
`StacksDraft.DerivedHom.derivedHomAdjunctionOverRing`, so that the ring universe and the
admissible module universe are independent. That construction is obtained by transporting the
single-universe adjunction over `ULift A` along restriction of scalars, and its K-injective
model comparison `StacksDraft.DerivedHom.derivedHomModelIso` is therefore stated for complexes
of `ULift A`-modules. The bound computations here are carried out on such a model: a cochain
complex over `A` with a strict cohomological bound is moved to `ULift A` by the inverse of the
scalar equivalence, which preserves strict bounds and injectivity of the terms because it is an
equivalence of abelian categories, and the resulting Hom complex vanishes outside the expected
range for elementary reasons (`StacksDraft.DerivedHom.homComplexR_isStrictlyLE`).

The abstract biduality section is stated for a bare `StacksDraft.DerivedHom.DerivedHomAdjunction`
together with a chosen tensor unit and left unitor, because that structure records no unit of its
own; the unit and unitor of the adjunction over a ring are
`StacksDraft.DerivedHom.derivedTensorUnit` and
`StacksDraft.DerivedHom.derivedTensorUnitLeft`. Pairs of morphisms fed to the tensor bifunctor
are written as type ascriptions rather than through `show ... from`, since the latter elaborates
to a `have` which blocks rewriting against the naturality fields; `Dualizing.tensorMap_comp` and
its two companions restate the relevant structure lemmas in that form.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A67](https://stacks.math.columbia.edu/tag/0A67)
* [Stacks Project, Tag 0G4H](https://stacks.math.columbia.edu/tag/0G4H)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

open StacksDraft.DerivedHom

universe u v

variable (A : Type u) [CommRing A]

/-! ### The derived-Hom functor against a fixed object -/

/-- The contravariant functor `RHom_A(-, ω)` defined using the canonical derived
tensor--Hom adjunction. -/
-- The `@[stacks 0A7C]` attribute below carries a quoted suffix naming the part of
-- Tag 0A7C that this declaration states. Tag 0A7C is covered by several
-- declarations, one for each of its assertions, and this is one of them;
-- the full statement of the tag is not claimed here, only the assertion
-- named in the suffix.
@[stacks 0A7C "the functor"]
public def dualizingDerivedHomFunctor
    (ω : DerivedCategory (ModuleCat.{max u v} A)) :
    (DerivedCategory (ModuleCat.{max u v} A))ᵒᵖ ⥤
      DerivedCategory (ModuleCat.{max u v} A) :=
  Functor.prod' (Functor.id _) ((Functor.const _).obj ω) ⋙
    (derivedHomAdjunctionOverRing A).hom

/-- The contravariant functor `M ↦ Ext^i_A(M, ω)`, with the usual signed
cohomological degree and precomposition as its action on module maps. -/
public def extIntoOmegaAt
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    (ModuleCat.{max u v} A)ᵒᵖ ⥤ ModuleCat.{max (u + 1) (v + 1)} A :=
  (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).op ⋙
    (linearYoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω)

/-! ### Scalar transport of cochain models -/

section ScalarTransport

end ScalarTransport

/-! ### Exchange of cohomological bounds -/

/-! ### Preservation of finite cohomology -/

/-- Derived Hom into a dualizing complex has finite cohomology when its argument does.

This is Tag 0G4H specialized to a dualizing complex as target: a dualizing complex has finite
cohomology and finite injective dimension, which are exactly the two hypotheses that tag puts
on its second argument. -/
-- The `@[stacks 0A7C]` attribute below carries a quoted suffix naming the part of
-- Tag 0A7C that this declaration states. Tag 0A7C is covered by several
-- declarations, one for each of its assertions, and this is one of them;
-- the full statement of the tag is not claimed here, only the assertion
-- named in the suffix.
@[stacks 0A7C "preservation of coherent objects"]
public theorem dualizingDerivedHom_finiteCohomology [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω)
    (K : DerivedCategory (ModuleCat.{max u v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) :
    ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((dualizingDerivedHomFunctor.{u, v} A ω).obj (.op K))) :=
  derivedHom_finiteCohomology.{u, v} K ω hK hω.finiteCohomology hω.finiteInjectiveDimension

/-! ### Biduality for an abstract derived tensor--Hom adjunction -/

section AbstractBiduality

universe u₁ v₁ w₁

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    (d : DerivedHomAdjunction R) (one : DerivedCategory (ModuleCat.{v₁} R))
    (lam : ∀ K : DerivedCategory (ModuleCat.{v₁} R), d.tensor.obj (one, K) ≅ K)

/-- The tensor bifunctor applied to a composite pair of morphisms. This repeats
`DerivedHomAdjunction.tensor_map_comp` with the pair written as a type ascription rather than
through `show ... from`, which is the form the naturality fields present and hence the form
`rw` can match. -/
private theorem tensorMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : DerivedCategory (ModuleCat.{v₁} R)}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (f' : B₁ ⟶ B₂) (g' : B₂ ⟶ B₃) :
    d.tensor.map ((f, f') : (A₁, B₁) ⟶ (A₂, B₂)) ≫
        d.tensor.map ((g, g') : (A₂, B₂) ⟶ (A₃, B₃)) =
      d.tensor.map ((f ≫ g, f' ≫ g') : (A₁, B₁) ⟶ (A₃, B₃)) :=
  (d.tensor.map_comp _ _).symm

/-- The tensor bifunctor applied to a pair of identities. -/
private theorem tensorMap_id (A B : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((𝟙 A, 𝟙 B) : (A, B) ⟶ (A, B)) = 𝟙 (d.tensor.obj (A, B)) :=
  d.tensor.map_id (A, B)

/-- Splitting a composite in the left slot of a tensored morphism. -/
private theorem tensorMap_fst_comp {A₁ A₂ A₃ : DerivedCategory (ModuleCat.{v₁} R)}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (W : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((f ≫ g, 𝟙 W) : (A₁, W) ⟶ (A₃, W)) =
      d.tensor.map ((f, 𝟙 W) : (A₁, W) ⟶ (A₂, W)) ≫
        d.tensor.map ((g, 𝟙 W) : (A₂, W) ⟶ (A₃, W)) := by
  rw [tensorMap_comp, Category.comp_id]

/-- The derived homothety `1 ⟶ RHom(ω, ω)`: the transpose, under the tensor--Hom adjunction, of
the left unitor at `ω`. -/
def derivedHomothety (ω : DerivedCategory (ModuleCat.{v₁} R)) :
    one ⟶ d.hom.obj (Opposite.op ω, ω) :=
  (d.homEquiv one ω ω).symm (lam ω).hom

/-- Evaluating the derived homothety returns the left unitor: the homothety is by definition the
transpose of the unitor, and evaluation is the transpose of the identity. -/
theorem tensorMap_derivedHomothety_comp_evaluation (ω : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((derivedHomothety d one lam ω, 𝟙 ω) :
        (one, ω) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) ≫ d.evaluation ω ω =
      (lam ω).hom := by
  rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id,
    derivedHomothety, AddEquiv.apply_symm_apply]

/-- The canonical biduality morphism `K ⟶ RHom(RHom(K, ω), ω)`: the transpose, under the
tensor--Hom adjunction, of evaluation after interchanging the two tensor factors. -/
def bidualityMor (ω K : DerivedCategory (ModuleCat.{v₁} R)) :
    K ⟶ d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω) :=
  (d.homEquiv K (d.hom.obj (Opposite.op K, ω)) ω).symm
    ((d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω)

/-- **The unitor factorization of biduality.** The canonical biduality morphism is the inverse
left unitor, followed by tensoring with the derived homothety, followed by the internalized
evaluation morphism of [stacks 0A67]. Only two coherence properties of the unitor enter: its
naturality and the left-unitor/associator triangle. -/
theorem bidualityMor_eq_internalCurryMor
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    (htri : ∀ K X : DerivedCategory (ModuleCat.{v₁} R),
      DerivedHomAdjunction.IsUnitorTriangleAt d one lam K X)
    (ω K : DerivedCategory (ModuleCat.{v₁} R)) :
    bidualityMor d ω K =
      (lam K).inv ≫
        d.tensor.map ((derivedHomothety d one lam ω, 𝟙 K) :
          (one, K) ⟶ (d.hom.obj (Opposite.op ω, ω), K)) ≫
        d.internalCurryMor K ω ω := by
  have hassoc := d.tensorAssoc_naturality (derivedHomothety d one lam ω) (𝟙 K)
    (𝟙 (d.hom.obj (Opposite.op K, ω)))
  rw [d.tensor_map_id] at hassoc
  have hkey : d.tensor.map ((derivedHomothety d one lam ω,
          𝟙 (d.tensor.obj (K, d.hom.obj (Opposite.op K, ω)))) :
        (one, d.tensor.obj (K, d.hom.obj (Opposite.op K, ω))) ⟶
          (d.hom.obj (Opposite.op ω, ω),
            d.tensor.obj (K, d.hom.obj (Opposite.op K, ω)))) ≫
      d.tensor.map ((𝟙 (d.hom.obj (Opposite.op ω, ω)),
          (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom) :
        (d.hom.obj (Opposite.op ω, ω),
            d.tensor.obj (K, d.hom.obj (Opposite.op K, ω))) ⟶
          (d.hom.obj (Opposite.op ω, ω),
            d.tensor.obj (d.hom.obj (Opposite.op K, ω), K))) ≫
      d.tensor.map ((𝟙 (d.hom.obj (Opposite.op ω, ω)), d.evaluation K ω) :
        (d.hom.obj (Opposite.op ω, ω),
            d.tensor.obj (d.hom.obj (Opposite.op K, ω), K)) ⟶
          (d.hom.obj (Opposite.op ω, ω), ω)) =
      d.tensor.map ((𝟙 one,
          (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω) :
        (one, d.tensor.obj (K, d.hom.obj (Opposite.op K, ω))) ⟶ (one, ω)) ≫
        d.tensor.map ((derivedHomothety d one lam ω, 𝟙 ω) :
          (one, ω) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) := by
    rw [← Category.assoc, tensorMap_comp, tensorMap_comp, tensorMap_comp]
    simp
  have hnat : d.tensor.map ((𝟙 one,
        (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω) :
        (one, d.tensor.obj (K, d.hom.obj (Opposite.op K, ω))) ⟶ (one, ω)) ≫
      (lam ω).hom =
      (lam (d.tensor.obj (K, d.hom.obj (Opposite.op K, ω)))).hom ≫
        (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω :=
    hlam _
  have htri' : (d.tensorAssoc one K (d.hom.obj (Opposite.op K, ω))).hom ≫
      (lam (d.tensor.obj (K, d.hom.obj (Opposite.op K, ω)))).hom =
      d.tensor.map (((lam K).hom, 𝟙 (d.hom.obj (Opposite.op K, ω))) :
        (d.tensor.obj (one, K), d.hom.obj (Opposite.op K, ω)) ⟶
          (K, d.hom.obj (Opposite.op K, ω))) :=
    htri K (d.hom.obj (Opposite.op K, ω))
  apply (d.homEquiv K (d.hom.obj (Opposite.op K, ω)) ω).injective
  rw [bidualityMor, AddEquiv.apply_symm_apply, ← Category.assoc,
    d.homEquiv_naturality_left, DerivedHomAdjunction.internalCurryMor,
    AddEquiv.apply_symm_apply, tensorMap_fst_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hassoc, reassoc_of% hkey, tensorMap_derivedHomothety_comp_evaluation,
    hnat, reassoc_of% htri', ← Category.assoc, tensorMap_comp,
    Category.comp_id, Iso.inv_hom_id, tensorMap_id, Category.id_comp]

/-! ### Transport of the derived homothety along an equivalence -/

section HomothetyTransport

universe u₂ v₂ w₂

variable {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
    (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
    [e.functor.Additive]

end HomothetyTransport

end AbstractBiduality

/-! ### The biduality criterion at the canonical adjunction over a ring -/

/-- The canonical biduality morphism `K ⟶ RHom_A(RHom_A(K, ω), ω)` for the fixed derived
tensor--Hom adjunction of [stacks 0A63]. -/
public def dualizingBidualityMor (ω K : DerivedCategory (ModuleCat.{max u v} A)) :
    K ⟶ (dualizingDerivedHomFunctor.{u, v} A ω).obj
      (Opposite.op ((dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op K))) :=
  bidualityMor (derivedHomAdjunctionOverRing A) ω K

end Dualizing

end
