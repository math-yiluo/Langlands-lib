module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Topology.Sheaves.Init
public import StacksCore.CategoryTheory.Idempotents.Countable
public import StacksFrontier.CategoryTheory.Triangulated.Functor

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Elementary results on triangulated categories

This file collects the elementary consequences of the axioms of a pre-triangulated category:
what a distinguished triangle on a given morphism is determined by, when a morphism of
triangles is unique, when a triangle splits, which morphisms have kernels and cokernels, how
distinguished triangles interact with products and coproducts, and the two constructions —
the nine diagram and the long exact sequence of a `δ`-functor — that a triangulated category
and a homological functor produce out of them.

Throughout, `C` (or `D`, `𝒟`) is a pre-triangulated category: an additive category with an
additive shift by `ℤ` and a class `distTriang C` of distinguished triangles satisfying the
axioms TR1, TR2 and TR3. The octahedron axiom TR4, `CategoryTheory.IsTriangulated`, is assumed
only where it is used, namely for the nine diagram.

## Main results

* `CategoryTheory.Pretriangulated.complete_distinguished_triangle_morphism₂_idempotent`: a
  commutative square between the morphism `mor₃` of a distinguished triangle and itself, with
  both vertical maps idempotent, extends to an *idempotent* endomorphism of that triangle.
* `CategoryTheory.Pretriangulated.isIso_biprod_desc_of_distTriang`: for a distinguished
  triangle `T` and any right inverse `s` of `T.mor₂`, the map `biprod.desc T.mor₁ s` is an
  isomorphism, so `s` splits the triangle.
* `CategoryTheory.Pretriangulated.isIdempotentComplete_of_hasCountableProducts_or_coproducts`:
  a pre-triangulated category with countable powers of every object is Karoubian, and so is
  one with countable copowers.
* `shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished`, in the
  `CategoryTheory.Pretriangulated` namespace: the shift preserves products and coproducts, and a
  product or coproduct of distinguished triangles is distinguished.
* `CategoryTheory.Pretriangulated.Triangle.hom_ext_of_hom₁_eq_of_hom₃_eq`: a morphism of
  distinguished triangles is determined by its two outer components, under any one of five
  `Hom`-vanishing conditions.
* `CategoryTheory.Triangulated.exists_nine_diagram`: a commutative square in a triangulated
  category extends to a `4 × 4` diagram whose rows and columns are distinguished triangles,
  all of whose squares commute except the lower right one, which anticommutes.
* Mathlib's `CategoryTheory.Functor.map_distinguished_iff`: a fully faithful exact
  functor of pre-triangulated categories reflects distinguished triangles (Stacks 05SQ).
* `CategoryTheory.Functor.DeltaFunctorStructure.isCohomologicalDeltaFunctor_comp_shift`: a
  homological functor composed with a `δ`-functor is a cohomological `δ`-functor.
* `comp_middle_zero_of_endomorphisms`: if `(0, b, 0)` and `(0, b', 0)` are endomorphisms of a
  distinguished triangle, then `b ∘ b' = 0`.
* `productTriangle_distinguished_iff`: the direct sum of two triangles is distinguished if and
  only if both summands are.
* `hasKernel_iff_hasCokernel_iff_split`: a morphism has a kernel if and only if it has a
  cokernel, if and only if it is isomorphic to `biprod.snd ≫ biprod.inl : K ⊞ Z ⟶ Z ⊞ Q`.

## References

* [Stacks, Tag 014B](https://stacks.math.columbia.edu/tag/014B)
* [Stacks, Tag 05QP](https://stacks.math.columbia.edu/tag/05QP)
* [Stacks, Tag 05QQ](https://stacks.math.columbia.edu/tag/05QQ)
* [Stacks, Tag 05QR](https://stacks.math.columbia.edu/tag/05QR)
* [Stacks, Tag 05QS](https://stacks.math.columbia.edu/tag/05QS)
* [Stacks, Tag 05QT](https://stacks.math.columbia.edu/tag/05QT)
* [Stacks, Tag 05QU](https://stacks.math.columbia.edu/tag/05QU)
* [Stacks, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW)
* [Stacks, Tag 05R0](https://stacks.math.columbia.edu/tag/05R0)
* [Stacks, Tag 05SQ](https://stacks.math.columbia.edu/tag/05SQ)
* [Stacks, Tag 05SR](https://stacks.math.columbia.edu/tag/05SR)
* [Stacks, Tag 0CRG](https://stacks.math.columbia.edu/tag/0CRG)
* [Stacks, Tag 0FWZ](https://stacks.math.columbia.edu/tag/0FWZ)
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory Category Limits Preadditive Pretriangulated

namespace CategoryTheory.Pretriangulated

/-! ### Uniqueness of the cone on a morphism -/

/-! ### Idempotent endomorphisms of a distinguished triangle -/

section Idempotent

section

variable {C : Type u} [Category.{v} C]

end

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end

end Idempotent

/-! ### A morphism is an isomorphism iff its cone vanishes -/

/-! ### A right inverse splits a distinguished triangle -/

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `T = (X, Y, Z, f, g, h)` be a distinguished triangle. A morphism `φ : X ⊕ Z ⟶ Y`
restricting to `f` on `X` and satisfying `φ ≫ g = pr₂` is an isomorphism. -/
private lemma isIso_of_comp_mor₂_eq_snd (T : Triangle C) (hT : T ∈ distTriang C)
    (φ : T.obj₁ ⊞ T.obj₃ ⟶ T.obj₂) (h₁ : biprod.inl ≫ φ = T.mor₁)
    (h₂ : φ ≫ T.mor₂ = biprod.snd) : IsIso φ :=
  have : IsSplitEpi T.mor₂ := IsSplitEpi.mk' ⟨biprod.inr ≫ φ, by simp [h₂]⟩
  isIso₂_of_isIso₁₃
    (Triangle.homMk (binaryBiproductTriangle T.obj₁ T.obj₃) T (𝟙 _) φ (𝟙 _)
      (by simpa [binaryBiproductTriangle] using h₁)
      (by simp [binaryBiproductTriangle, h₂])
      (by simp [binaryBiproductTriangle, T.mor₃_eq_zero_of_epi₂ hT inferInstance]))
    (binaryBiproductTriangle_distinguished _ _) hT (IsIso.id _) (IsIso.id _)

/-- Let `T = (X, Y, Z, f, g, h)` be a distinguished triangle in a
pre-triangulated category. For any right inverse `s : Z ⟶ Y` of `g`, the map
`f ⊕ s : X ⊕ Z ⟶ Y` is an isomorphism. -/
@[stacks 05QT "(2): for any right inverse `s` of `g`, the map `f ⊕ s : X ⊕ Z ⟶ Y` is an
  isomorphism."]
theorem isIso_biprod_desc_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 T.obj₃) :
    IsIso (biprod.desc T.mor₁ s) :=
  isIso_of_comp_mor₂_eq_snd T hT _ (by simp)
    (by ext <;> simp [hs, comp_distTriang_mor_zero₁₂ _ hT])

end Split

/-! ### Countable (co)products make a pre-triangulated category Karoubian -/

section Karoubian

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a pre-triangulated category a split epimorphism has a kernel. -/
private lemma hasKernel_of_isSplitEpi {X Y : C} (f : X ⟶ Y) [IsSplitEpi f] : HasKernel f := by
  obtain ⟨W, i, h, hT⟩ := distinguished_cocone_triangle₁ f
  have hif : i ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hh : h = 0 := by simpa using section_ f ≫= comp_distTriang_mor_zero₂₃ _ hT
  have : Mono i := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).1 hh
  have fac : ∀ {W' : C} (g' : W' ⟶ X), g' ≫ f = 0 → ∃ m : W' ⟶ W, g' = m ≫ i :=
    fun g' hg' => Triangle.coyoneda_exact₂ _ hT g' hg'
  exact HasLimit.mk ⟨KernelFork.ofι i hif, KernelFork.IsLimit.ofι i hif
    (fun {_} g' hg' => (fac g' hg').choose)
    (fun {_} g' hg' => (fac g' hg').choose_spec.symm)
    (fun {_} g' hg' m hm => (cancel_mono i).1 (by rw [hm]; exact (fac g' hg').choose_spec))⟩

/-- In a pre-triangulated category a split monomorphism has a cokernel. -/
private lemma hasCokernel_of_isSplitMono {X Y : C} (f : X ⟶ Y) [IsSplitMono f] :
    HasCokernel f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hh : h = 0 := by
    have h₀ : h ≫ (CategoryTheory.shiftFunctor C 1).map f = 0 :=
      comp_distTriang_mor_zero₃₁ _ hT
    calc h = h ≫ (CategoryTheory.shiftFunctor C 1).map (f ≫ retraction f) := by simp
      _ = 0 := by rw [Functor.map_comp, ← Category.assoc, h₀, zero_comp]
  have : Epi g := (Triangle.mor₃_eq_zero_iff_epi₂ _ hT).1 hh
  have fac : ∀ {Z' : C} (g' : Y ⟶ Z'), f ≫ g' = 0 → ∃ m : Z ⟶ Z', g' = g ≫ m :=
    fun g' hg' => Triangle.yoneda_exact₂ _ hT g' hg'
  exact HasColimit.mk ⟨CokernelCofork.ofπ g hfg, CokernelCofork.IsColimit.ofπ g hfg
    (fun {_} g' hg' => (fac g' hg').choose)
    (fun {_} g' hg' => (fac g' hg').choose_spec.symm)
    (fun {_} g' hg' m hm => (cancel_epi g).1 (by rw [hm]; exact (fac g' hg').choose_spec))⟩

end

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A pre-triangulated category in which every object has a countable power
`∏_{n : ℕ} Z` is Karoubian, i.e. idempotent complete; and so is one in which every object has a
countable copower `∐_{n : ℕ} Z`. In particular a pre-triangulated category with countable
products, or with countable coproducts, is Karoubian. -/
@[stacks 05QW]
theorem isIdempotentComplete_of_hasCountableProducts_or_coproducts :
    (∀ [∀ Z : C, HasProduct fun _ : ℕ => Z], IsIdempotentComplete C) ∧
      (∀ [∀ Z : C, HasCoproduct fun _ : ℕ => Z], IsIdempotentComplete C) := by
  refine ⟨?_, ?_⟩
  · intro _
    exact isIdempotentComplete_of_hasCountableProducts fun f _ => hasKernel_of_isSplitEpi f
  · intro _
    exact isIdempotentComplete_of_hasCountableCoproducts fun f _ => hasCokernel_of_isSplitMono f

end Karoubian

/-! ### Products and coproducts of distinguished triangles -/

section Products

section

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The shifted coprojections exhibit `(∐ X)⟦n⟧` as a coproduct of the `(X i)⟦n⟧`. -/
private noncomputable def isColimitCofanShift {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) :
    IsColimit (Cofan.mk ((∐ X)⟦n⟧) fun i => (Sigma.ι X i)⟦n⟧') :=
  isColimitOfHasCoproductOfPreservesColimit (CategoryTheory.shiftFunctor C n) X

/-- A family of morphisms out of the shifted summands descends to `(∐ X)⟦n⟧`. -/
private lemma exists_shift_desc {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) {A : C}
    (β : ∀ i, (X i)⟦n⟧ ⟶ A) : ∃ d : (∐ X)⟦n⟧ ⟶ A, ∀ i, (Sigma.ι X i)⟦n⟧' ≫ d = β i :=
  ⟨Cofan.IsColimit.desc (isColimitCofanShift X n) β,
    fun i => Cofan.IsColimit.fac (isColimitCofanShift X n) β i⟩

/-- Two morphisms out of `(∐ X)⟦n⟧` agreeing on the shifted coprojections are equal. -/
private lemma shift_sigma_hom_ext {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) {A : C}
    {u v : (∐ X)⟦n⟧ ⟶ A} (h : ∀ i, (Sigma.ι X i)⟦n⟧' ≫ u = (Sigma.ι X i)⟦n⟧' ≫ v) : u = v :=
  Cofan.IsColimit.hom_ext (isColimitCofanShift X n) u v h

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A morphism `f : X⟦1⟧ ⟶ A` out of the shifted first object of a distinguished triangle
`(X, Y, Z, f₁, g, h)` with `h ≫ f = 0` factors through `f₁⟦1⟧'`. -/
private lemma yoneda_exact₁' (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (f : T.obj₁⟦(1 : ℤ)⟧ ⟶ A) (hf : T.mor₃ ≫ f = 0) :
    ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ A, f = T.mor₁⟦(1 : ℤ)⟧' ≫ g := by
  obtain ⟨g₀, hg₀⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) f hf
  obtain ⟨g, hg⟩ : ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ A, f = (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ g := ⟨g₀, hg₀⟩
  exact ⟨-g, by rw [hg, Preadditive.neg_comp, Preadditive.comp_neg]⟩

/-- A coproduct of distinguished triangles is distinguished. -/
private lemma stacks_coproductTriangle_distinguished {I : Type w} (T : I → Triangle C)
    (hT : ∀ i, T i ∈ distTriang C)
    [HasCoproduct fun i => (T i).obj₁] [HasCoproduct fun i => (T i).obj₂]
    [HasCoproduct fun i => (T i).obj₃] :
    Triangle.mk (Limits.Sigma.map fun i => (T i).mor₁) (Limits.Sigma.map fun i => (T i).mor₂)
        (Limits.Sigma.desc fun i =>
          (T i).mor₃ ≫ (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧') ∈ distTriang C := by
  set f₁ : (∐ fun i => (T i).obj₁) ⟶ (∐ fun i => (T i).obj₂) :=
    Limits.Sigma.map fun i => (T i).mor₁ with hf₁
  obtain ⟨Z, f₂, f₃, hT'⟩ := distinguished_cocone_triangle f₁
  let T' : Triangle C := Triangle.mk f₁ f₂ f₃
  change T' ∈ distTriang C at hT'
  let Φ : ∀ i, T i ⟶ T' := fun i => completeDistinguishedTriangleMorphism (T i) T' (hT i) hT'
    (Sigma.ι (fun i => (T i).obj₁) i) (Sigma.ι (fun i => (T i).obj₂) i) (by simp [T', hf₁])
  have hcomm₂ : ∀ i, (T i).mor₂ ≫ (Φ i).hom₃ = Sigma.ι (fun i => (T i).obj₂) i ≫ f₂ :=
    fun i => (Φ i).comm₂
  have hcomm₃ : ∀ i, (T i).mor₃ ≫ (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧'
      = (Φ i).hom₃ ≫ f₃ := fun i => (Φ i).comm₃
  set ψ : (∐ fun i => (T i).obj₃) ⟶ Z := Limits.Sigma.desc fun i => (Φ i).hom₃ with hψ
  have hι : ∀ i, Sigma.ι (fun i => (T i).obj₃) i ≫ ψ = (Φ i).hom₃ := fun i => by simp [hψ]
  have hψ₂ : (Limits.Sigma.map fun i => (T i).mor₂) ≫ ψ = f₂ := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, Sigma.ι_map, Category.assoc, hι, hcomm₂]
  have hψ₃ : (Limits.Sigma.desc fun i =>
      (T i).mor₃ ≫ (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧') = ψ ≫ f₃ := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_comp_desc, ← Category.assoc, hι, hcomm₃]
  set S : Triangle C := Triangle.mk (Limits.Sigma.map fun i => (T i).mor₁)
    (Limits.Sigma.map fun i => (T i).mor₂)
    (Limits.Sigma.desc fun i =>
      (T i).mor₃ ≫ (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧') with hS
  let Ψ : S ⟶ T' := Triangle.homMk S T' (𝟙 _) (𝟙 _) ψ (by simp [S, T', hf₁])
    (by simpa [S, T'] using hψ₂) (by simpa [S, T'] using hψ₃)
  suffices h : IsIso ψ by
    have : IsIso Ψ := Triangle.isIso_of_isIsos Ψ (inferInstanceAs (IsIso (𝟙 S.obj₁)))
      (inferInstanceAs (IsIso (𝟙 S.obj₂))) h
    exact isomorphic_distinguished _ hT' _ (asIso Ψ)
  refine isIso_of_coyoneda_map_bijective ψ (fun A => ⟨?_, ?_⟩)
  · suffices hepi : Epi ψ by
      intro a₁ a₂ ha
      simpa only [← cancel_epi ψ] using ha
    rw [Preadditive.epi_iff_cancel_zero]
    intro B u hu
    have hu₂ : f₂ ≫ u = 0 := by rw [← hψ₂, Category.assoc, hu, comp_zero]
    obtain ⟨g, hg₀⟩ := Triangle.yoneda_exact₃ T' hT' u hu₂
    have hg : u = f₃ ≫ g := hg₀
    have hg' : ∀ i, (T i).mor₃ ≫ ((Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧' ≫ g) = 0 := by
      intro i
      rw [← Category.assoc, hcomm₃, Category.assoc, ← hg, ← hι, Category.assoc, hu, comp_zero]
    choose β hβ using fun i => yoneda_exact₁' (T i) (hT i) _ (hg' i)
    obtain ⟨d, hd⟩ := exists_shift_desc (fun i => (T i).obj₂) (1 : ℤ) β
    have hgd : g = f₁⟦(1 : ℤ)⟧' ≫ d := by
      refine shift_sigma_hom_ext (fun i => (T i).obj₁) (1 : ℤ) fun i => ?_
      have h₁ : (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧' ≫ f₁⟦(1 : ℤ)⟧'
          = (T i).mor₁⟦(1 : ℤ)⟧' ≫ (Sigma.ι (fun i => (T i).obj₂) i)⟦(1 : ℤ)⟧' := by
        rw [← Functor.map_comp, ← Functor.map_comp, hf₁, Sigma.ι_map]
      rw [hβ i, ← Category.assoc, h₁, Category.assoc, hd i]
    have hzero : f₃ ≫ f₁⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ T' hT'
    rw [hg, hgd, ← Category.assoc, hzero, zero_comp]
  · intro a
    have hz : f₁ ≫ (Limits.Sigma.map fun i => (T i).mor₂) = 0 := by
      refine Sigma.hom_ext _ _ fun i => ?_
      rw [comp_zero, ← Category.assoc, hf₁, Sigma.ι_map, Category.assoc, Sigma.ι_map,
        ← Category.assoc, comp_distTriang_mor_zero₁₂ _ (hT i), zero_comp]
    have hz₂ : f₁ ≫ ((Limits.Sigma.map fun i => (T i).mor₂) ≫ a) = 0 := by
      rw [← Category.assoc, hz, zero_comp]
    obtain ⟨a'₀, ha'₀⟩ := Triangle.yoneda_exact₂ T' hT'
      ((Limits.Sigma.map fun i => (T i).mor₂) ≫ a) hz₂
    obtain ⟨a', ha'⟩ : ∃ a' : Z ⟶ A,
        (Limits.Sigma.map fun i => (T i).mor₂) ≫ a = f₂ ≫ a' := ⟨a'₀, ha'₀⟩
    have key : ∀ i, (T i).mor₂ ≫ (Sigma.ι (fun i => (T i).obj₃) i ≫ (a - ψ ≫ a')) = 0 := by
      intro i
      rw [← Category.assoc, ← Sigma.ι_map (fun i => (T i).mor₂) i, Category.assoc,
        Preadditive.comp_sub, ha', ← Category.assoc, hψ₂, sub_self, comp_zero]
    choose b hb using fun i => Triangle.yoneda_exact₃ (T i) (hT i) _ (key i)
    obtain ⟨e, he⟩ := exists_shift_desc (fun i => (T i).obj₁) (1 : ℤ) b
    refine ⟨a' + f₃ ≫ e, ?_⟩
    have hsub : a - ψ ≫ a' = (Limits.Sigma.desc fun i =>
        (T i).mor₃ ≫ (Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧') ≫ e := by
      refine Sigma.hom_ext _ _ fun i => ?_
      rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, he i]
      exact hb i
    change ψ ≫ (a' + f₃ ≫ e) = a
    rw [Preadditive.comp_add, ← Category.assoc, ← hψ₃, ← hsub]
    abel

/-- Let `C` be a pre-triangulated category and `I` an index type.
(1)(a) The shift functors preserve `I`-indexed products, i.e. if `∏ Xᵢ` exists then
`(∏ Xᵢ)⟦n⟧` together with the shifted projections is a product of the `Xᵢ⟦n⟧`;
(1)(b) dually, they preserve `I`-indexed coproducts.
(2)(a) If `Xᵢ → Yᵢ → Zᵢ → Xᵢ⟦1⟧` is a family of distinguished triangles whose products
exist, then `∏ Xᵢ → ∏ Yᵢ → ∏ Zᵢ → (∏ Xᵢ)⟦1⟧` is distinguished;
(2)(b) if their coproducts exist, then `∐ Xᵢ → ∐ Yᵢ → ∐ Zᵢ → (∐ Xᵢ)⟦1⟧` is distinguished. -/
@[stacks 0CRG]
theorem
    shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished
    (I : Type w) :
    (∀ n : ℤ, PreservesLimitsOfShape (Discrete I) (CategoryTheory.shiftFunctor C n)) ∧
    (∀ n : ℤ, PreservesColimitsOfShape (Discrete I) (CategoryTheory.shiftFunctor C n)) ∧
    (∀ T : I → Triangle C, (∀ i, T i ∈ distTriang C) →
      ∀ [HasProduct fun i => (T i).obj₁] [HasProduct fun i => (T i).obj₂]
        [HasProduct fun i => (T i).obj₃] [HasProduct fun i => (T i).obj₁⟦(1 : ℤ)⟧],
        productTriangle T ∈ distTriang C) ∧
    (∀ T : I → Triangle C, (∀ i, T i ∈ distTriang C) →
      ∀ [HasCoproduct fun i => (T i).obj₁] [HasCoproduct fun i => (T i).obj₂]
        [HasCoproduct fun i => (T i).obj₃],
        Triangle.mk (Limits.Sigma.map fun i => (T i).mor₁)
            (Limits.Sigma.map fun i => (T i).mor₂)
            (Limits.Sigma.desc fun i =>
              (T i).mor₃ ≫ (Limits.Sigma.ι (fun i => (T i).obj₁) i)⟦(1 : ℤ)⟧') ∈
          distTriang C) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance,
    fun T hT => productTriangle_distinguished T hT,
    fun T hT => stacks_coproductTriangle_distinguished T hT⟩

end Products

/-! ### Uniqueness of a morphism of distinguished triangles -/

section HomExt

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

end HomExt

end CategoryTheory.Pretriangulated

/-! ### The nine diagram -/

namespace CategoryTheory.Triangulated

open Triangulated

section NineDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end NineDiagram

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

end

end CategoryTheory.Triangulated

namespace CategoryTheory.Functor

/-! ### A homological functor composed with a `δ`-functor -/

namespace DeltaFunctorStructure

section Biproducts

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasBinaryBiproducts 𝒜]
  {ℬ : Type*} [Category ℬ] [Preadditive ℬ] [HasBinaryBiproducts ℬ] [Balanced ℬ]

/-- If `0 ⟶ F(X₁) ⟶ F(X₁ ⊞ X₂) ⟶ F(X₂)` is exact, then `F` preserves the biproduct
`X₁ ⊞ X₂`. -/
private lemma preservesBinaryBiproduct_of_exact_map_biprod (F : 𝒜 ⥤ ℬ)
    [F.PreservesZeroMorphisms] {X₁ X₂ : 𝒜}
    (ex : (ShortComplex.mk (F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂))
      (F.map (biprod.snd : X₁ ⊞ X₂ ⟶ X₂))
      (by rw [← F.map_comp, biprod.inl_snd, F.map_zero])).Exact) :
    PreservesBinaryBiproduct X₁ X₂ F := by
  have : Mono (F.biprodComparison X₁ X₂) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z f hf
    obtain ⟨g, rfl⟩ := ex.lift' f (by simpa using hf =≫ biprod.snd)
    rw [show g = 0 from by simpa [← F.map_comp] using hf =≫ biprod.fst, zero_comp]
  exact preservesBinaryBiproduct_of_mono_biprodComparison _

end Biproducts

section

open ZeroObject

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {ℬ : Type*} [Category ℬ] [Abelian ℬ]
  {𝒟 : Type*} [Category 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {G : 𝒜 ⥤ 𝒟}

/-- A `δ`-functor sends the zero object to a zero object. -/
private lemma isZero_obj_zero (h : DeltaFunctorStructure 𝒜 𝒟 G) :
    IsZero (G.obj (0 : 𝒜)) := by
  have hS : (ShortComplex.mk (𝟙 (0 : 𝒜)) (0 : (0 : 𝒜) ⟶ (0 : 𝒜)) (by simp)).ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance)
      (isZero_zero 𝒜)).shortExact
  refine Triangle.isZero₃_of_isIso₁ _ (h.distinguished hS) ?_
  dsimp
  rw [G.map_id]
  infer_instance

/-- The exactness of `H ⁿ(G(A)) ⟶ H ⁿ(G(B)) ⟶ H ⁿ(G(C))` in the middle, for a short exact
sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`. -/
private lemma exact_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G) (H : 𝒟 ⥤ ℬ)
    [H.IsHomological] [H.ShiftSequence ℤ] {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((G ⋙ H.shift n).map S.f) ((G ⋙ H.shift n).map S.g)
      (H.homologySequence_comp _ (h.distinguished hS) n)).Exact :=
  H.homologySequence_exact₂ _ (h.distinguished hS) n

/-- The functors `H ⁿ ∘ G` are additive. -/
private lemma additive_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G) (H : 𝒟 ⥤ ℬ)
    [H.IsHomological] [H.ShiftSequence ℤ] (n : ℤ) : (G ⋙ H.shift n).Additive := by
  have : G.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object (isZero_obj_zero h).isoZero
  have : PreservesBinaryBiproducts (G ⋙ H.shift n) :=
    ⟨fun {X₁ X₂} => preservesBinaryBiproduct_of_exact_map_biprod _
      (exact_comp_shift h H (ShortComplex.Splitting.ofHasBinaryBiproduct X₁ X₂).shortExact n)⟩
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The morphism of distinguished triangles that a `δ`-functor attaches to a morphism `φ` of
short exact sequences, with components `G.map φ.τ₁`, `G.map φ.τ₂` and `G.map φ.τ₃`. -/
private def mapTriangleHom (h : DeltaFunctorStructure 𝒜 𝒟 G) {S S' : ShortComplex 𝒜}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') :
    Triangle.mk (G.map S.f) (G.map S.g) (h.δ hS) ⟶
      Triangle.mk (G.map S'.f) (G.map S'.g) (h.δ hS') :=
  Triangle.homMk _ _ (G.map φ.τ₁) (G.map φ.τ₂) (G.map φ.τ₃)
    (by simpa using (congrArg G.map φ.comm₁₂).symm)
    (by simpa using (congrArg G.map φ.comm₂₃).symm)
    (h.δ_naturality hS hS' φ)

/-- A homological functor composed with a `δ`-functor is a cohomological `δ`-functor. Let
`G : 𝒜 ⥤ 𝒟` be a `δ`-functor from an abelian category to a pre-triangulated category, with
`δ`-functor structure `h`, let `H : 𝒟 ⥤ ℬ` be a homological functor into an abelian category, and
assume `H ⁻¹(G(A)) = 0` for every `A` in `𝒜`. Let `δ` be the connecting
morphism `H ⁿ(G(C)) ⟶ H ⁿ⁺¹(G(A))` that the long exact homology sequence of `H` attaches to the
image under `G` of a short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`. Then
`{H ⁿ ∘ G, δ}_{n ≥ 0}` is a cohomological `δ`-functor from `𝒜` to `ℬ`: the functors `H ⁿ ∘ G`
are additive, the sequence
`0 ⟶ H ⁰(G(A)) ⟶ H ⁰(G(B)) ⟶ H ⁰(G(C)) ⟶ H ¹(G(A)) ⟶ H ¹(G(B)) ⟶ ⋯` is exact, and `δ` is
natural in the short exact sequence. -/
@[stacks 05SR]
theorem isCohomologicalDeltaFunctor_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G)
    (H : 𝒟 ⥤ ℬ) [H.IsHomological] [H.ShiftSequence ℤ]
    (hH : ∀ A : 𝒜, IsZero ((H.shift (-1 : ℤ)).obj (G.obj A)))
    (δ : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ n : ℕ,
      (G ⋙ H.shift (n : ℤ)).obj S.X₃ ⟶ (G ⋙ H.shift ((n : ℤ) + 1)).obj S.X₁)
    (hδ : ∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ), δ hS n =
      H.homologySequenceδ (Triangle.mk (G.map S.f) (G.map S.g) (h.δ hS)) n ((n : ℤ) + 1) rfl) :
    (∀ n : ℕ, (G ⋙ H.shift (n : ℤ)).Additive) ∧
    (∀ {S : ShortComplex 𝒜}, S.ShortExact → Mono ((G ⋙ H.shift (0 : ℤ)).map S.f)) ∧
    (∀ {S : ShortComplex 𝒜} (_ : S.ShortExact) (n : ℕ),
      ∃ hz : (G ⋙ H.shift (n : ℤ)).map S.f ≫ (G ⋙ H.shift (n : ℤ)).map S.g = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
      ∃ hz : (G ⋙ H.shift (n : ℤ)).map S.g ≫ δ hS n = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
      ∃ hz : δ hS n ≫ (G ⋙ H.shift ((n : ℤ) + 1)).map S.f = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S S' : ShortComplex 𝒜} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (n : ℕ),
      (G ⋙ H.shift (n : ℤ)).map φ.τ₃ ≫ δ hS' n =
        δ hS n ≫ (G ⋙ H.shift ((n : ℤ) + 1)).map φ.τ₁) := by
  simp only [hδ]
  refine ⟨fun n => additive_comp_shift h H n, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hS => (H.homologySequence_mono_shift_map_mor₁_iff _ (h.distinguished hS) (-1) 0
      (by ring)).2 ((hH _).eq_of_src _ _)
  · exact fun hS n => ⟨_, exact_comp_shift h H hS n⟩
  · exact fun hS n => ⟨H.comp_homologySequenceδ _ (h.distinguished hS) n _ rfl,
      H.homologySequence_exact₃ _ (h.distinguished hS) n _ rfl⟩
  · exact fun hS n => ⟨H.homologySequenceδ_comp _ (h.distinguished hS) n _ rfl,
      H.homologySequence_exact₁ _ (h.distinguished hS) n _ rfl⟩
  · exact fun hS hS' φ n => H.homologySequenceδ_naturality (mapTriangleHom h hS hS' φ) n _ rfl

end

end DeltaFunctorStructure

end CategoryTheory.Functor

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

end

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

end

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section Sketch

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end Sketch

end

end
