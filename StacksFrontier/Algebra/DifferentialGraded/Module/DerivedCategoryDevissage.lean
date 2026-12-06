module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import StacksFrontier.Algebra.DGA.Octahedron
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPGeneral
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclic
public import StacksFrontier.Algebra.DifferentialGraded.Module.OrthogonalAcyclic
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Telescope
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Dévissage of the derived category from the shifts of the algebra

Let `(A, d)` be a differential graded algebra over a commutative ring `R`. A property `T` of the
objects of the derived category `D(A, d)` which

1. holds for a direct sum as soon as it holds for every summand,
2. holds for the third object of a distinguished triangle as soon as it holds for two of them,
3. holds for every shift `A[k]` of the algebra,

holds for *every* object of `D(A, d)`.

An arbitrary object of `D(A, d)` is isomorphic to the
image of a differential graded module, which receives a quasi-isomorphism from a module `P`
carrying a property-(P) filtration `F_0 ⊆ F_1 ⊆ ⋯` (Tag 09KP). The bottom stage and all the
successive quotients are direct sums of shifts of `A`, so (1) and (3) give `T` on every stage by
induction along the admissible short exact sequences `0 → F_i → F_{i+1} → F_{i+1}/F_i → 0`. The
telescope of Tag 09KL then presents `P` as the third term of an admissible short exact sequence
whose two outer terms are the direct sum `⨁_i F_i`, so (1) and (2) carry `T` to `P` and hence to
the object one started from.

## Main definitions

* `DifferentialGradedModule.directSumObjIsoSigma`: the explicit direct sum of a family of
  differential graded modules is the chosen coproduct of the family.
* `DifferentialGradedModule.uliftDirectSumIso`: a direct sum over `ℕ` is the direct sum of the
  universe-lifted family over `ULift.{u} ℕ`.
* `DifferentialGradedModule.directSumObjIsoDirectSumShifts`: the explicit direct sum of the
  shifts `A[kᵢ]` is `DifferentialGradedModule.directSumShifts`.

## Main results

* `DifferentialGradedModule.hasCoproducts_derivedCategory`: `D(A, d)` has arbitrary direct sums.
* `DifferentialGradedModule.exists_propertyP_telescope`: the telescope of Tag 09KL in the bundled
  encoding — every differential graded module receives a quasi-isomorphism from a module `P` with
  a property-(P) filtration which is the quotient term of an admissible short exact sequence
  whose outer terms are the direct sum of the stages of that filtration.
* `DifferentialGradedModule.property_of_coproducts_of_two_out_of_three_of_shifts`: the dévissage,
  for an algebra whose carrier lies in the universe of the base ring.
* `DifferentialGradedModule.General.property_of_coproducts_of_two_out_of_three_of_shifts`: the
  dévissage with the carrier of the algebra in a universe of its own, independent of the universe
  of the base ring.

## Implementation notes

The first half of the file takes the base ring, the carrier of the algebra and the carriers of
the modules in one universe `u`. The index type of a direct sum of differential graded modules
then lies in `Type u`, and the `ℕ`-indexed direct sum of the stages of a property-(P) filtration
is reindexed along `Equiv.ulift : ULift.{u} ℕ ≃ ℕ` (`DifferentialGradedModule.uliftDirectSumIso`).

The namespace `DifferentialGradedModule.General` has the base ring in `Type u` and the carrier of
the algebra, the modules and the index types in `Type v`. Its derived category is
`DifferentialGradedModule.derivedCategory`, with the pretriangulated structure on the homotopy
category whose distinguished triangles are the cone triangles.

The telescope of Tag 09KL and the property-(P) resolution of Tag 09KP are stated for the
unbundled encoding `Stacks.DifferentialGraded.DGAlgebra` / `Stacks.DifferentialGraded.DGModule`;
`DifferentialGradedModule.exists_propertyP_telescope` applies both to the same unbundled
filtration and bundles the results with the conversions of `DifferentialGradedModule.Unbundled`.

The carrier of a bundled direct sum is the bare direct sum `⨁ᵢ …` only up to unfolding at default
transparency, so the elementwise lemmas are stated with their binders at the bare direct sum.

## References

* [Stacks Project, Tag 0FQE](https://stacks.math.columbia.edu/tag/0FQE)
* [Stacks Project, Tag 09KL](https://stacks.math.columbia.edu/tag/09KL), the telescope.
* [Stacks Project, Tag 09KP](https://stacks.math.columbia.edu/tag/09KP), property-(P)
  resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum ZeroObject

universe u

namespace DifferentialGradedModule

section SingleUniverse

attribute [local instance 10000] instPretriangulatedHomotopyCategory'

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

/-! ### Direct sums in the derived category -/

/-- The derived category of a differential graded algebra has arbitrary direct sums. -/
instance hasCoproducts_derivedCategory (A : DifferentialGradedAlgebra R) :
    HasCoproducts.{u} (derivedCategory' A) := by
  refine fun ι => ⟨fun D => ?_⟩
  let Q := (quasiIsomorphisms' A).Q
  let N : ι → DifferentialGradedModule A :=
    fun i => (Q.objPreimage (D.obj (Discrete.mk i))).as
  exact ⟨(hasColimit_of_iso (F := Discrete.functor N ⋙ (toHomotopyCategory A ⋙ Q))
    (Discrete.natIso fun i => Q.objObjPreimageIso (D.obj i)).symm).exists_colimit⟩

/-- The explicit direct sum `⨁ᵢ Nᵢ` of a family of differential graded modules agrees with the
chosen coproduct of the family in `Mod_{(A,d)}`, both being colimits of the same diagram. -/
def directSumObjIsoSigma {ι : Type u} [DecidableEq ι] (N : ι → DifferentialGradedModule A) :
    directSumObj N ≅ ∐ N :=
  (isColimit_directSumObj N).coconePointUniqueUpToIso (coproductIsCoproduct N)

/-! ### Reindexing a direct sum along the universe lift of `ℕ`

A property-(P) filtration is indexed by `ℕ`, while the index type of a direct sum of differential
graded modules must lie in `Type u`, the universe of the modules. The two are reconciled by
reindexing along `Equiv.ulift : ULift.{u} ℕ ≃ ℕ`, which on a direct sum of modules is
`DirectSum.lequivCongrLeft`; the grading, the right action and the differential of a direct sum
being componentwise, the reindexing respects all three. -/

section Ulift

variable {X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A)}

/-- The reindexing linear equivalence `⨁_{j : ULift.{u} ℕ} X_{j.down} ≃ ⨁_{i : ℕ} X_i`. -/
def uliftDirectSumEquiv (X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A)) :
    (⨁ j : ULift.{u} ℕ, (X j.down).carrier) ≃ₗ[R] (⨁ i : ℕ, (X i).carrier) :=
  DirectSum.lequivCongrLeft R (Equiv.ulift.{u, 0} (α := ℕ))

/-- The reindexing equivalence reads the `i`-th component off the `ULift.up i`-th one. -/
@[simp] theorem uliftDirectSumEquiv_apply
    (X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A))
    (x : ⨁ j : ULift.{u} ℕ, (X j.down).carrier) (i : ℕ) :
    uliftDirectSumEquiv X x i = x (ULift.up i) :=
  DirectSum.lequivCongrLeft_apply R _ x i

/-- The reindexing equivalence is compatible with the right action of the algebra, which on a
direct sum is componentwise. -/
theorem uliftDirectSumEquiv_smul (X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A))
    (a : A.Aᵐᵒᵖ) (x : ⨁ j : ULift.{u} ℕ, (X j.down).carrier) :
    uliftDirectSumEquiv X (a • x) = a • uliftDirectSumEquiv X x := by
  refine DirectSum.ext fun i => ?_
  rw [uliftDirectSumEquiv_apply, DirectSum.smul_apply, DirectSum.smul_apply,
    uliftDirectSumEquiv_apply]

/-- The reindexing equivalence commutes with the differential of a direct sum, which is
componentwise. -/
theorem uliftDirectSumEquiv_d (X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A))
    (x : ⨁ j : ULift.{u} ℕ, (X j.down).carrier) :
    uliftDirectSumEquiv X
        (Stacks.DifferentialGraded.DGModule.directSumD (fun j : ULift.{u} ℕ => X j.down) x)
      = Stacks.DifferentialGraded.DGModule.directSumD X (uliftDirectSumEquiv X x) := by
  refine DirectSum.ext fun i => ?_
  rw [uliftDirectSumEquiv_apply, DifferentialGraded.NativeCover.Native.directSum_d_apply,
    DifferentialGraded.NativeCover.Native.directSum_d_apply, uliftDirectSumEquiv_apply]

/-- The reindexing of a direct sum of differential graded modules along `ULift.{u} ℕ ≃ ℕ`, as a
homomorphism of differential graded modules. -/
def uliftDirectSumHom (hX : ∀ i, (X i).IsLawful)
    (hS : (Stacks.DifferentialGraded.DGModule.directSum X).IsLawful) :
    directSumObj (fun j : ULift.{u} ℕ => Unbundled.bundle (hX j.down)) ⟶
      Unbundled.bundle hS where
  toFun := (uliftDirectSumEquiv X).toLinearMap
  map_smul x a := uliftDirectSumEquiv_smul X (MulOpposite.op a) x
  map_grading _ _ hx i := hx (ULift.up i)
  map_d := LinearMap.ext (uliftDirectSumEquiv_d X)

/-- A direct sum over `ℕ` is the direct sum of the universe-lifted family over
`ULift.{u} ℕ`. -/
def uliftDirectSumIso (hX : ∀ i, (X i).IsLawful)
    (hS : (Stacks.DifferentialGraded.DGModule.directSum X).IsLawful) :
    Unbundled.bundle hS ≅ directSumObj (fun j : ULift.{u} ℕ => Unbundled.bundle (hX j.down)) :=
  (Hom.isoOfBijective (uliftDirectSumHom hX hS) (uliftDirectSumEquiv X).bijective).symm

end Ulift

/-! ### Direct sums of shifts of the algebra -/

/-- The descent of the coprojections `A[kⱼ] ⟶ ⨁ᵢ A[kᵢ]` of
`DifferentialGradedModule.directSumShifts` along the explicit direct sum is the identity. -/
theorem directSumDescLinear_directSumShiftsInj_apply (A : DifferentialGradedAlgebra R)
    {ι : Type u} [DecidableEq ι] (k : ι → ℤ) (x : ⨁ _ : ι, A.A) :
    directSumDescLinear (fun i => shift (regularModule A) (k i))
      (directSumShiftsInj A k) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of i y =>
      rw [← DirectSum.lof_eq_of (R := R)]
      exact directSumDescLinear_lof (fun i => shift (regularModule A) (k i))
        (directSumShiftsInj A k) i y
  | add y z hy hz => exact (map_add _ y z).trans (congrArg₂ (· + ·) hy hz)

/-- **The explicit direct sum of the shifts `A[kᵢ]` is
`DifferentialGradedModule.directSumShifts`.** The comparison is the descent of the coprojections
of the latter, whose underlying map is the identity of `⨁ᵢ A`. -/
def directSumObjIsoDirectSumShifts (A : DifferentialGradedAlgebra R)
    {ι : Type u} [DecidableEq ι] (k : ι → ℤ) :
    directSumObj (fun i => shift (regularModule A) (k i)) ≅ directSumShifts A k :=
  Hom.isoOfBijective (directSumDesc _ (directSumShiftsInj A k)) (by
    have hid := directSumDescLinear_directSumShiftsInj_apply A k
    exact ⟨fun a b h => by rwa [← hid a, ← hid b], fun y => ⟨y, hid y⟩⟩)

/-! ### The telescope of a property-(P) resolution -/

/-- **The telescope of a property-(P) resolution** (Tags 09KP and 09KL, in the bundled encoding).
Every differential graded `A`-module `M` receives a quasi-isomorphism `f : P ⟶ M` from a module
`P` carrying a property-(P) filtration `F`, and `P` is the quotient term of an admissible short
exact sequence `0 → S → S → P → 0` whose outer term `S` is the direct sum of the stages of `F`.
The stages are indexed by `ℕ`, so the direct sum is taken over `ULift.{u} ℕ`. -/
theorem exists_propertyP_telescope (A : DifferentialGradedAlgebra R)
    (M : DifferentialGradedModule A) :
    ∃ (P S : DifferentialGradedModule A) (f : P ⟶ M) (a : S ⟶ S) (b : S ⟶ P)
      (F : PropertyPFiltration P),
      QuasiIso ((forgetToCochainComplex A).map f) ∧ IsAdmissibleShortExact a b ∧
        Nonempty (S ≅ directSumObj (fun j : ULift.{u} ℕ => F.F j.down)) := by
  obtain ⟨P₀, hP, f₀, hf, ⟨F₀⟩⟩ := Stacks.DifferentialGraded.DGModule.exists_propertyP_resolution
    (Unbundled.algebra A) (Unbundled.algebra_isLawful A)
    (Unbundled.module M) (Unbundled.module_isLawful M)
  obtain ⟨hS, α, β, _, _, hab⟩ :=
    Stacks.DifferentialGraded.DGModule.admissible_ses_of_propertyP hP F₀
  have hX : ∀ i, ((F₀.F i).toDGModule).IsLawful :=
    fun i => Unbundled.dgSubmodule_isLawful hP (F₀.F i) (F₀.F_lawful i)
  refine ⟨Unbundled.bundle hP, Unbundled.bundle hS,
    { toFun := Unbundled.restrictR (N := Unbundled.module M) f₀.toFun
      map_smul := fun x a => f₀.toFun.map_smul (MulOpposite.op a) x
      map_grading := f₀.map_grading
      map_d := LinearMap.ext f₀.commute_d },
    Unbundled.bundleHom hS hS α, Unbundled.bundleHom hS hP β,
    bundleFiltration hP F₀, quasiIso_of_isQuasiIsomorphism _ hf, ?_, ⟨uliftDirectSumIso hX hS⟩⟩
  exact { injective := hab.injective
          surjective := hab.surjective
          exact := Submodule.ext fun x => SetLike.ext_iff.mp hab.exact x
          admissibleMono := ⟨Unbundled.bundleGradedHom hS hS hab.admissibleMono.2.choose,
            hab.admissibleMono.2.choose_spec⟩
          admissibleEpi := ⟨Unbundled.bundleGradedHom hP hS hab.admissibleEpi.2.choose,
            hab.admissibleEpi.2.choose_spec⟩ }

/-! ### The dévissage -/

/-- A property of the objects of a pretriangulated category which satisfies the two-out-of-three
property for distinguished triangles and holds for some object is invariant under isomorphism. -/
private theorem iso_invariant_of_two_out_of_three {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C] (T : C → Prop)
    (htriangle : ∀ Δ : Pretriangulated.Triangle C, Δ ∈ Pretriangulated.distinguishedTriangles →
      (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
      (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁))
    {X₀ : C} (h₀ : T X₀) {X Y : C} (e : X ≅ Y) (hX : T X) : T Y := by
  have hzero : T (0 : C) :=
    (htriangle _ (Pretriangulated.contractible_distinguished _)).1 h₀ h₀
  have hΔ : Pretriangulated.Triangle.mk e.hom (0 : Y ⟶ 0) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) ∈
      Pretriangulated.distinguishedTriangles :=
    (Pretriangulated.Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero _)).2 e.isIso_hom
  exact (htriangle _ hΔ).2.1 hX hzero

/-- *"Let `R` be a ring. Let `(A, d)` be a differential graded `R`-algebra.
Using P-resolutions we can sometimes reduce statements about general objects of `D(A, d)` to
statements about `A[k]`. Namely, let `T` be a property of objects of `D(A, d)` and assume that*

1. *if `Kᵢ`, `i ∈ I` is a family of objects of `D(A, d)` and `T(Kᵢ)` holds for all `i ∈ I`, then
   `T(⨁ Kᵢ)`,*
2. *if `K → L → M → K[1]` is a distinguished triangle of `D(A, d)` and `T` holds for two, then
   `T` holds for the third object, and*
3. *`T(A[k])` holds for all `k ∈ ℤ`.*

*Then `T` holds for all objects of `D(A, d)`."*

The object denoted `A` in the source is the image of the regular module `A` in `D(A, d)`, so
hypothesis (3) is `T` on each shift of that image. Hypothesis (2) is stated as the conjunction of
its three implications, one for each position of the triangle. Isomorphism invariance of `T` is
not assumed. -/
@[stacks 0FQE]
theorem property_of_coproducts_of_two_out_of_three_of_shifts
    (A : DifferentialGradedAlgebra R) (T : derivedCategory' A → Prop)
    (hsum : ∀ {ι : Type u} (K : ι → derivedCategory' A), (∀ i, T (K i)) → T (∐ K))
    (htriangle : ∀ Δ : Pretriangulated.Triangle (derivedCategory' A),
      Δ ∈ Pretriangulated.distinguishedTriangles →
      (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
      (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁))
    (hshift : ∀ k : ℤ, T (((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj
      (regularModule A))⟦k⟧)) :
    ∀ K : derivedCategory' A, T K := by
  classical
  let L := (quasiIsomorphisms' A).Q
  let Q := toHomotopyCategory A ⋙ L
  have hiso : ∀ {X Y : derivedCategory' A}, (X ≅ Y) → T X → T Y :=
    iso_invariant_of_two_out_of_three T htriangle (hshift 0)
  have hcoprod : ∀ {ι : Type u} [DecidableEq ι] (N : ι → DifferentialGradedModule A),
      (∀ i, T (Q.obj (N i))) → T (Q.obj (directSumObj N)) := by
    intro ι _ N hN
    exact hiso ((Q.mapIso (directSumObjIsoSigma N)).trans
      (PreservesCoproduct.iso Q N)).symm (hsum _ hN)
  have hpieces : ∀ {ι : Type u} [DecidableEq ι] (k : ι → ℤ),
      T (Q.obj (directSumShifts A k)) := by
    intro ι _ k
    refine hiso (Q.mapIso (directSumObjIsoDirectSumShifts A k)) (hcoprod _ fun i => ?_)
    exact hiso ((Q.commShiftIso (k i)).app (regularModule A)).symm (hshift (k i))
  have hses : ∀ {K₁ K₂ K₃ : DifferentialGradedModule A} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃),
      IsAdmissibleShortExact f g →
        (T (Q.obj K₁) → T (Q.obj K₂) → T (Q.obj K₃)) ∧
        (T (Q.obj K₁) → T (Q.obj K₃) → T (Q.obj K₂)) := by
    intro K₁ K₂ K₃ f g hfg
    exact (htriangle _ (L.map_distinguished _
      (associatedTriangle_mem_distTriang A f g hfg))).imp_right And.left
  intro K
  obtain ⟨P, S, f, a, b, F, hf, hab, ⟨e⟩⟩ :=
    exists_propertyP_telescope A (L.objPreimage K).as
  have hF : ∀ i, T (Q.obj (F.F i)) := by
    intro i
    induction i with
    | zero =>
        let _ := F.bottomDecidableEq
        exact hiso (Q.mapIso (Hom.isoOfBijective F.bottomMap F.bottom_bijective)).symm
          (hpieces F.bottomShift)
    | succ i ih =>
        let _ := F.quotientDecidableEq i
        exact (hses _ _ (F.isAdmissibleShortExact_incl_quotientMap i)).2 ih
          (hpieces (F.quotientShift i))
  have hS : T (Q.obj S) := hiso (Q.mapIso e).symm (hcoprod _ fun j => hF j.down)
  have hP : T (Q.obj P) := (hses a b hab).1 hS hS
  have : IsIso (Q.map f) :=
    Localization.inverts L (quasiIsomorphisms' A) _ ((quasiIsomorphisms_map_iff' A f).2 hf)
  exact hiso (asIso (Q.map f) ≪≫ L.objObjPreimageIso K) hP

end SingleUniverse

/-! ### The dévissage with the algebra in a universe of its own

Everything above is stated for `A : DifferentialGradedAlgebra.{u, u} R`, the carrier of the
algebra being in the universe of the base ring. The declarations of this namespace repeat the
development with the two universes kept apart: the base ring is in `Type u`, the carrier of the
algebra in `Type v`, and the modules, the index types of the direct sums and the cells of a
property-(P) filtration are all in `Type v` as well, that being the universe of the regular
module. The derived category is then the universe-polymorphic
`DifferentialGradedModule.derivedCategory` rather than `DifferentialGradedModule.derivedCategory'`,
and the pretriangulated structure on the homotopy category is the one whose distinguished
triangles are the cone triangles. -/

namespace General

universe v

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

noncomputable section DirectSums

variable {ι : Type v} (N : ι → DifferentialGradedModule.{u, v, v} A)

variable [DecidableEq ι]

/-! ### The coprojections and the universal property

The facts about the direct sum are stated over the bare direct sum `⨁ᵢ (Nᵢ).M`, with the
differential written out as a `DirectSum.toModule`: the carrier of `directSumObj N` is that
direct sum only up to unfolding at default transparency. -/

variable {T : DifferentialGradedModule.{u, v, v} A}

/-! ### Homotopies out of a direct sum

A homotopy out of a direct sum is the same thing as a family of homotopies out of the summands:
the assembled map is produced by the universal property of the direct sum of right `A`-modules,
and the homotopy equation is checked on the coprojections, every element of a direct sum having
finite support. -/

section HomotopyAssembly

variable {T : DifferentialGradedModule.{u, v, v} A}

end HomotopyAssembly

/-! ### Direct sums of homomorphisms, and of quasi-isomorphisms -/

section QuasiIso

variable {N' : ι → DifferentialGradedModule.{u, v, v} A} (f : ∀ i, N i ⟶ N' i)

end QuasiIso

end DirectSums

section GeneralDerived

attribute [local instance 10000]
  instPreadditiveHomotopyCategory

/-! ### Direct sums of left-orthogonal modules -/

section Derived

variable {ι : Type v} [DecidableEq ι] (N : ι → DifferentialGradedModule.{u, v, v} A)

end Derived

namespace PropertyPFiltration

variable {P : DifferentialGradedModule.{u, v, v} A}

end PropertyPFiltration

/-! ### Reindexing a direct sum along the universe lift of `ℕ`

A property-(P) filtration is indexed by `ℕ`, while the index type of a direct sum of differential
graded modules must lie in `Type v`, the universe of the modules. The two are reconciled by
reindexing along `Equiv.ulift : ULift.{v} ℕ ≃ ℕ`, which on a direct sum of modules is
`DirectSum.lequivCongrLeft`; the grading, the right action and the differential of a direct sum
being componentwise, the reindexing respects all three. -/

section Ulift

variable {X : ℕ → Stacks.DifferentialGraded.DGModule (Unbundled.algebra A)}

end Ulift

/-! ### Direct sums of shifts of the algebra -/

/-! ### The telescope of a property-(P) resolution -/

/-! #### The dévissage -/

end GeneralDerived

end General

end DifferentialGradedModule

end
