module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeHom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StacksFrontier.CategoryTheory.Triangulated.Elementary
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Splitting a bounded complex into its cohomologies, and `Ext` via resolutions

## Main results

* `DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero`:
  a bounded object of the derived category with no `Ext^p`, `p ≥ 2`, between its cohomologies
  in strictly decreasing degrees is isomorphic to the direct sum of its cohomologies.
* `DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero`:
  the same conclusion for every bounded object, when `Ext²` vanishes between all pairs of
  objects of `𝒜`.
* `ExtByResolutions.ext_via_injective_resolution_bijective`,
  `ExtByResolutions.ext_via_projective_resolution_bijective`: `Ext` groups computed by an
  injective resolution of the second variable or a projective resolution of the first.

## Implementation notes

The two splitting results are stated for objects of the unbounded derived category satisfying
`DerivedCategory.IsGE a` and `DerivedCategory.IsLE b` rather than inside
`DerivedCategory.Bounded`, which is the same hypothesis and is how Mathlib states the
neighbouring lemmas; accordingly the direct sum of the cohomologies is the finite biproduct over
`Finset.Icc a b`, the derived category of an abelian category having no reason to admit infinite
coproducts. The isomorphism to that biproduct depends on a choice of splitting of each truncation
triangle, so only its existence is asserted.

## References

* [Stacks Project 0EWX](https://stacks.math.columbia.edu/tag/0EWX)
* [Stacks Project 0GM4](https://stacks.math.columbia.edu/tag/0GM4)
-/

@[expose] public section

universe w' w v u

namespace DerivedCategory

/-! ### Splitting a bounded complex into its cohomologies -/

section

open CategoryTheory Limits Pretriangulated Triangulated

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D]

/-- If every morphism `X' ⟶ Y'` is zero, so is every morphism between objects isomorphic to
`X'` and to `Y'`. -/
private lemma hom_eq_zero_of_iso {X X' Y Y' : D} (eX : X ≅ X') (eY : Y ≅ Y')
    (h : ∀ g : X' ⟶ Y', g = 0) (f : X ⟶ Y) : f = 0 := by
  rw [← cancel_epi eX.inv, ← cancel_mono eY.hom]
  simpa using h (eX.inv ≫ f ≫ eY.hom)

end

section

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  [HasBinaryBiproducts D]

/-- A finite biproduct is the biproduct of the summands away from one index and the summand
at that index. -/
private noncomputable def biproductIsoBiprodRestrict {J : Type} [Fintype J] [DecidableEq J]
    (F : J → D) (j₀ : J) :
    (⨁ F) ≅ (⨁ Subtype.restrict (fun j => j ≠ j₀) F) ⊞ F j₀ where
  hom := biprod.lift (biproduct.toSubtype F _) (biproduct.π F j₀)
  inv := biprod.desc (biproduct.fromSubtype F _) (biproduct.ι F j₀)
  hom_inv_id := by
    rw [biprod.lift_desc]
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
    by_cases hj : j = j₀ <;> by_cases hk : k = j₀ <;>
      subst_vars <;> simp_all [biproduct.ι_π]
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [biproduct.fromSubtype_π, biproduct.ι_toSubtype]

/-- The elements of `Finset.Icc a b` other than `b` are the elements of
`Finset.Icc a (b - 1)`. -/
private def equivIccErase (a b : ℤ) (hab : a ≤ b) :
    ((Finset.Icc a (b - 1) : Finset ℤ)) ≃
      {j : ((Finset.Icc a b : Finset ℤ)) //
        j ≠ ⟨b, by simp only [Finset.mem_Icc]; omega⟩} where
  toFun i :=
    ⟨⟨i.1, by have := Finset.mem_Icc.mp i.2; simp only [Finset.mem_Icc]; omega⟩, by
      have := Finset.mem_Icc.mp i.2
      simp only [ne_eq, Subtype.mk.injEq]
      omega⟩
  invFun j :=
    ⟨j.1.1, by
      have h₁ := Finset.mem_Icc.mp j.1.2
      have h₂ : (j.1 : ℤ) ≠ b := by simpa only [ne_eq, Subtype.ext_iff] using j.2
      simp only [Finset.mem_Icc]
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting off the summand of index `b` from a biproduct indexed by `Finset.Icc a b`. -/
private noncomputable def biproductIccIso (F : ℤ → D) (a b : ℤ) (hab : a ≤ b) :
    (⨁ fun i : (Finset.Icc a b : Finset ℤ) => F i.1) ≅
      (⨁ fun i : (Finset.Icc a (b - 1) : Finset ℤ) => F i.1) ⊞ F b :=
  biproductIsoBiprodRestrict _ ⟨b, by simp only [Finset.mem_Icc]; omega⟩ ≪≫
    biprod.mapIso (biproduct.whiskerEquiv
      (g := fun i : (Finset.Icc a (b - 1) : Finset ℤ) => F i.1)
      (equivIccErase a b hab).symm fun _ => Iso.refl _) (Iso.refl _)

omit [HasBinaryBiproducts D] in
/-- A biproduct indexed by an empty `Finset.Icc a b` is a zero object. -/
private lemma isZero_biproductIcc (F : ℤ → D) (a b : ℤ) (hab : b < a) :
    IsZero (⨁ fun i : (Finset.Icc a b : Finset ℤ) => F i.1) := by
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext _ _ fun j => ?_
  have := Finset.mem_Icc.mp j.2
  omega

end

section

open CategoryTheory Limits Pretriangulated Triangulated

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If the third object of a distinguished triangle is `≥ b`, the first morphism is an
isomorphism on `H^i` for `i < b`. -/
private lemma isIso_homologyFunctor_map_of_isGE {L K M : DerivedCategory C} (u : L ⟶ K)
    (v : K ⟶ M) (w : M ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u v w ∈ distTriang (DerivedCategory C)) (i b : ℤ) (hi : i < b)
    [M.IsGE b] : IsIso ((homologyFunctor C i).map u) := by
  have h₁ := HomologySequence.mono_homologyMap_mor₁_iff (Triangle.mk u v w) hT (i - 1) i (by omega)
  have h₂ := HomologySequence.epi_homologyMap_mor₁_iff (Triangle.mk u v w) hT i
  dsimp at h₁ h₂
  have : Mono ((homologyFunctor C i).map u) := by
    rw [h₁]
    exact (isZero_of_isGE M b (i - 1) (by omega)).eq_of_src _ _
  have : Epi ((homologyFunctor C i).map u) := by
    rw [h₂]
    exact (isZero_of_isGE M b i hi).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

/-- If the first object of a distinguished triangle is `≤ a`, the second morphism is an
isomorphism on `H^i` for `a < i`. -/
private lemma isIso_homologyFunctor_map_of_isLE {L K M : DerivedCategory C} (u : L ⟶ K)
    (v : K ⟶ M) (w : M ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u v w ∈ distTriang (DerivedCategory C)) (i a : ℤ) (hi : a < i)
    [L.IsLE a] : IsIso ((homologyFunctor C i).map v) := by
  have h₁ := HomologySequence.mono_homologyMap_mor₂_iff (Triangle.mk u v w) hT i
  have h₂ := HomologySequence.epi_homologyMap_mor₂_iff (Triangle.mk u v w) hT i (i + 1) (by omega)
  dsimp at h₁ h₂
  have : Mono ((homologyFunctor C i).map v) := by
    rw [h₁]
    exact (isZero_of_isLE L a i hi).eq_of_src _ _
  have : Epi ((homologyFunctor C i).map v) := by
    rw [h₂]
    exact (isZero_of_isLE L a (i + 1) (by omega)).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

/-- The truncation `τ_{< b}K ⟶ K` is an isomorphism on `H^i` for `i < b`. -/
private noncomputable def homologyTruncLTIso (K : DerivedCategory C) (i b : ℤ) (hi : i < b) :
    (homologyFunctor C i).obj ((TStructure.t.truncLT b).obj K) ≅ (homologyFunctor C i).obj K :=
  have := isIso_homologyFunctor_map_of_isGE ((TStructure.t.truncLTι b).app K)
    ((TStructure.t.truncGEπ b).app K) ((TStructure.t.truncGEδLT b).app K)
    (TStructure.t.triangleLTGE_distinguished b K) i b hi
  asIso ((homologyFunctor C i).map ((TStructure.t.truncLTι b).app K))

/-- The truncation `K ⟶ τ_{≥ b}K` is an isomorphism on `H^b`. -/
private noncomputable def homologyTruncGEIso (K : DerivedCategory C) (b : ℤ) :
    (homologyFunctor C b).obj ((TStructure.t.truncGE b).obj K) ≅ (homologyFunctor C b).obj K :=
  have := isIso_homologyFunctor_map_of_isLE ((TStructure.t.truncLTι b).app K)
    ((TStructure.t.truncGEπ b).app K) ((TStructure.t.truncGEδLT b).app K)
    (TStructure.t.triangleLTGE_distinguished b K) b (b - 1) (by omega)
  (asIso ((homologyFunctor C b).map ((TStructure.t.truncGEπ b).app K))).symm

/-- The cohomology of `X[1]` in degree `j` is the cohomology of `X` in degree `1 + j`. -/
private noncomputable def homologyShiftIso (X : DerivedCategory C) (j k : ℤ) (h : 1 + j = k) :
    (homologyFunctor C j).obj (X⟦(1 : ℤ)⟧) ≅ (homologyFunctor C k).obj X :=
  ((homologyFunctor C 0).shiftIso 1 j k h).app X

/-- An object of the derived category which is cohomologically concentrated in degree `j` is
its `j`-th cohomology placed in degree `j`. -/
private lemma nonempty_iso_singleFunctor_obj_homology (Z : DerivedCategory C) (j : ℤ)
    [Z.IsGE j] [Z.IsLE j] :
    Nonempty (Z ≅ (singleFunctor C j).obj ((homologyFunctor C j).obj Z)) := by
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z j
  exact ⟨e ≪≫ (singleFunctor C j).mapIso (((homologyFunctor C j).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso (C := C) j).app W).symm)⟩

/-- A distinguished triangle with vanishing connecting morphism is split: this is
[Stacks, Tag 05QT]. -/
private lemma nonempty_iso_biprod_of_mor₃_eq_zero (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) (h : T.mor₃ = 0) :
    Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃) := by
  have := T.epi₂ hT h
  have := isSplitEpi_of_epi T.mor₂
  have := isIso_biprod_desc_of_distTriang T hT (section_ T.mor₂) (IsSplitEpi.id T.mor₂)
  exact ⟨(asIso (biprod.desc T.mor₁ (section_ T.mor₂))).symm⟩

/-- A morphism into an object concentrated in a single degree vanishes as soon as morphisms
into that degree's cohomology, placed in that degree, vanish. -/
private lemma hom_eq_zero_of_isGE_of_isLE (X Z Z' : DerivedCategory C) (j : ℤ)
    [Z.IsGE j] [Z.IsLE j]
    (e : (homologyFunctor C j).obj Z ≅ (homologyFunctor C j).obj Z')
    (hyp : ∀ g : X ⟶ (singleFunctor C j).obj ((homologyFunctor C j).obj Z'), g = 0)
    (f : X ⟶ Z) : f = 0 :=
  (nonempty_iso_singleFunctor_obj_homology Z j).elim fun e' =>
    hom_eq_zero_of_iso (Iso.refl X) (e' ≪≫ (singleFunctor C j).mapIso e) hyp f

/-- The induction on the amplitude of `Y` behind
`hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero`: the case `b ≤ a + n`. -/
private lemma hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero_aux
    (X : DerivedCategory C) (n : ℕ) :
    ∀ (a b : ℤ) (Y : DerivedCategory C), b ≤ a + n → ∀ [Y.IsGE a] [Y.IsLE b],
      (∀ (j : ℤ), a ≤ j → j ≤ b →
        ∀ (g : X ⟶ (singleFunctor C j).obj ((homologyFunctor C j).obj Y)), g = 0) →
      ∀ (f : X ⟶ Y), f = 0 := by
  induction n with
  | zero =>
      intro a b Y hb _ _ hyp f
      rcases lt_or_ge b a with hba | hba
      · exact (TStructure.t.isZero Y b a hba).eq_of_tgt _ _
      · have hab : a = b := by omega
        subst hab
        exact hom_eq_zero_of_isGE_of_isLE X Y Y a (Iso.refl _) (hyp a le_rfl le_rfl) f
  | succ n ih =>
      intro a b Y hb _ _ hyp f
      rcases lt_or_ge b a with hba | hba
      · exact (TStructure.t.isZero Y b a hba).eq_of_tgt _ _
      have hv : f ≫ (TStructure.t.truncGEπ b).app Y = 0 :=
        hom_eq_zero_of_isGE_of_isLE X _ Y b (homologyTruncGEIso Y b) (hyp b hba le_rfl) _
      obtain ⟨g, hg⟩ := (Triangle.mk _ _ _).coyoneda_exact₂
        (TStructure.t.triangleLTGE_distinguished b Y) f hv
      have hg0 : g = 0 :=
        ih a (b - 1) ((TStructure.t.truncLT b).obj Y) (by omega)
          (fun j hj hj' g' => hom_eq_zero_of_iso (Iso.refl X)
            ((singleFunctor C j).mapIso (homologyTruncLTIso Y j b (by omega)))
            (hyp j hj (by omega)) g') g
      simpa [hg0] using hg

/-- **The key vanishing.** Let `Y` have cohomology only in `[a, b]`. If every morphism from `X`
to `H^j(Y)` placed in degree `j` vanishes for `a ≤ j ≤ b`, then every morphism `X ⟶ Y`
vanishes. -/
private lemma hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero
    (X Y : DerivedCategory C) (a b : ℤ) [Y.IsGE a] [Y.IsLE b]
    (hyp : ∀ (j : ℤ), a ≤ j → j ≤ b →
      ∀ (g : X ⟶ (singleFunctor C j).obj ((homologyFunctor C j).obj Y)), g = 0)
    (f : X ⟶ Y) : f = 0 :=
  hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero_aux X (b - a).toNat a b Y
    (by omega) hyp f

/-- **The connecting morphism of the top truncation triangle vanishes.** Let `K` have
cohomology only in `[a, b]` and suppose there is no nonzero morphism
`H^i(K)[-i] ⟶ H^j(K)[-k]` when `k + 1 = j < i`. Then the connecting morphism
`τ_{≥ b}K ⟶ (τ_{< b}K)[1]` is zero: the object `(τ_{< b}K)[1]` has cohomology only in
`[a - 1, b - 2]`, its cohomology in degree `j` is `H^{j + 1}(K)`, and `τ_{≥ b}K` is
`H^b(K)[-b]`, so each group to be killed is one of those assumed to vanish. -/
private lemma truncGEδLT_app_eq_zero (K : DerivedCategory C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (hyp : ∀ (i j k : ℤ), j < i → k + 1 = j →
      ∀ f : (singleFunctor C i).obj ((homologyFunctor C i).obj K) ⟶
        (singleFunctor C k).obj ((homologyFunctor C j).obj K), f = 0) :
    (TStructure.t.truncGEδLT b).app K = 0 := by
  have : (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧).IsGE (a - 1) :=
    TStructure.t.isGE_shift _ a 1 (a - 1) (by omega)
  have : (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧).IsLE (b - 2) :=
    TStructure.t.isLE_shift _ (b - 1) 1 (b - 2) (by omega)
  obtain ⟨eM⟩ := nonempty_iso_singleFunctor_obj_homology ((TStructure.t.truncGE b).obj K) b
  refine hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero
    ((TStructure.t.truncGE b).obj K) (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧) (a - 1) (b - 2)
    (fun j hj hj' g => ?_) _
  exact hom_eq_zero_of_iso (eM ≪≫ (singleFunctor C b).mapIso (homologyTruncGEIso K b))
    ((singleFunctor C j).mapIso (homologyShiftIso _ j (j + 1) (by omega) ≪≫
      homologyTruncLTIso K (j + 1) b (by omega))) (hyp b (j + 1) j (by omega) rfl) g

/-- **The induction.** `K` with cohomology in `[a, b]` and no morphisms between the shifts of
its cohomology objects is the biproduct of them: the case `b + 1 ≤ a + n`. -/
private lemma nonempty_iso_biproduct_aux (n : ℕ) :
    ∀ (a b : ℤ) (K : DerivedCategory C), b + 1 ≤ a + n → ∀ [K.IsGE a] [K.IsLE b],
      (∀ (i j k : ℤ), j < i → k + 1 = j →
        ∀ f : (singleFunctor C i).obj ((homologyFunctor C i).obj K) ⟶
          (singleFunctor C k).obj ((homologyFunctor C j).obj K), f = 0) →
      Nonempty (K ≅ ⨁ fun i : (Finset.Icc a b : Finset ℤ) =>
        (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj K)) := by
  induction n with
  | zero =>
      intro a b K hab _ _ _
      exact ⟨(TStructure.t.isZero K b a (by omega)).iso (isZero_biproductIcc
        (fun i => (singleFunctor C i).obj ((homologyFunctor C i).obj K)) a b (by omega))⟩
  | succ n ih =>
      intro a b K hab _ _ hyp
      rcases lt_or_ge b a with hba | hba
      · exact ih a b K (by omega) hyp
      obtain ⟨e₁⟩ := nonempty_iso_biprod_of_mor₃_eq_zero _
        (TStructure.t.triangleLTGE_distinguished b K) (truncGEδLT_app_eq_zero K a b hyp)
      obtain ⟨eM⟩ := nonempty_iso_singleFunctor_obj_homology ((TStructure.t.truncGE b).obj K) b
      have hypL : ∀ (i j k : ℤ), j < i → k + 1 = j →
          ∀ f : (singleFunctor C i).obj
                ((homologyFunctor C i).obj ((TStructure.t.truncLT b).obj K)) ⟶
              (singleFunctor C k).obj
                ((homologyFunctor C j).obj ((TStructure.t.truncLT b).obj K)), f = 0 := by
        intro i j k hij hkj f
        by_cases hi : i < b
        · by_cases hj : j < b
          · exact hom_eq_zero_of_iso ((singleFunctor C i).mapIso (homologyTruncLTIso K i b hi))
              ((singleFunctor C k).mapIso (homologyTruncLTIso K j b hj)) (hyp i j k hij hkj) f
          · exact ((singleFunctor C k).map_isZero
              (isZero_of_isLE _ (b - 1) j (by omega))).eq_of_tgt _ _
        · exact ((singleFunctor C i).map_isZero
            (isZero_of_isLE _ (b - 1) i (by omega))).eq_of_src _ _
      obtain ⟨e₂⟩ := ih a (b - 1) ((TStructure.t.truncLT b).obj K) (by omega) hypL
      exact ⟨e₁ ≪≫ biprod.mapIso (e₂ ≪≫ biproduct.mapIso fun i =>
          (singleFunctor C i.1).mapIso
            (homologyTruncLTIso K i.1 b (by have := Finset.mem_Icc.mp i.2; omega)))
          (eM ≪≫ (singleFunctor C b).mapIso (homologyTruncGEIso K b)) ≪≫
        (biproductIccIso (fun i => (singleFunctor C i).obj ((homologyFunctor C i).obj K)) a b
          hba).symm⟩

variable [HasExt.{w'} C]

/-- The vanishing of `Ext^p_𝒜(A, B)` says that every morphism `A[0] ⟶ B[0][p]` in the derived
category is zero. -/
private lemma shiftedHom_eq_zero_of_forall_ext_eq_zero (A B : C) (p : ℕ)
    (h : ∀ e : Abelian.Ext.{w'} A B p, e = 0)
    (g : (singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦(p : ℤ)⟧) : g = 0 := by
  have hg : (Abelian.Ext.homEquiv.symm g).hom = 0 := by
    rw [h (Abelian.Ext.homEquiv.symm g)]
    exact Abelian.Ext.zero_hom (X := A) (Y := B) (n := p)
  simpa [Abelian.Ext.hom] using hg

/-- The translation of the vanishing of `Ext^p_𝒜(A, B)` into the vanishing of the group of
morphisms from `A` placed in degree `m` to `B` placed in degree `k`, where `p + k = m`. -/
private lemma hom_eq_zero_of_forall_ext_eq_zero (A B : C) (m k : ℤ) (p : ℕ)
    (hp : (p : ℤ) + k = m) (h : ∀ e : Abelian.Ext.{w'} A B p, e = 0)
    (f : (singleFunctor C m).obj A ⟶ (singleFunctor C k).obj B) : f = 0 := by
  refine (shiftFunctor (DerivedCategory C) m).map_injective ?_
  rw [Functor.map_zero]
  exact hom_eq_zero_of_iso (((singleFunctors C).shiftIso m 0 m (by omega)).app A)
    (((singleFunctors C).shiftIso m (k - m) k (by omega)).app B ≪≫
      (((singleFunctors C).shiftIso (p : ℤ) (k - m) 0 (by omega)).app B).symm)
    (shiftedHom_eq_zero_of_forall_ext_eq_zero A B p h) _

/-- **A bounded complex with no higher Ext between its cohomologies is the sum of them.**
Let `𝒜` be an abelian category and let `K` be an object of `D(𝒜)` whose cohomology vanishes
outside `[a, b]`. If `Ext^p_𝒜(H^i(K), H^j(K)) = 0` for all `p ≥ 2` and all `i > j`, then `K` is
isomorphic to the direct sum `⨁_{a ≤ i ≤ b} H^i(K)[-i]` of its cohomologies. The isomorphism
depends on choices of splittings, so only its existence is asserted. For `a = b` this is
`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`. -/
@[stacks 0GM4]
public theorem nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero
    (K : DerivedCategory C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (h : ∀ (i j : ℤ) (p : ℕ), j < i → 2 ≤ p →
      ∀ e : Abelian.Ext.{w'} ((homologyFunctor C i).obj K) ((homologyFunctor C j).obj K) p,
        e = 0) :
    Nonempty (K ≅ ⨁ fun i : Finset.Icc a b =>
      (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj K)) :=
  nonempty_iso_biproduct_aux (b + 1 - a).toNat a b K (by omega) fun i j k hij hkj f =>
    hom_eq_zero_of_forall_ext_eq_zero _ _ i k (i - k).toNat (by omega)
      (h i j (i - k).toNat hij (by omega)) f

end

section

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C]

end

section

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{w'} C]

end

end DerivedCategory

end

section

@[expose] public section

/-
# Problem Description

Throughout, `A` (here `C`) is an abelian category. We work with cochain
complexes indexed by `Z` (Mathlib: `CochainComplex C ℤ`).

- `K(A)` denotes the homotopy category `HomotopyCategory C (ComplexShape.up ℤ)`,
  with quotient functor `HomotopyCategory.quotient C (ComplexShape.up ℤ)`.
- `D(A)` denotes the derived category `DerivedCategory C`, with localization
  functors `DerivedCategory.Q` (from complexes) and `DerivedCategory.Qh` (from
  the homotopy category). We assume `[HasDerivedCategory C]`.
- `[n]` (i.e. `(-)⟦n⟧`) is the shift functor by `n : ℤ` on cochain complexes, on
  `K(A)` and on `D(A)`. All localization/quotient functors commute with the
  shift (`DerivedCategory.Qh.commShiftIso`), and
  `Qh.obj (quotient.obj X) ≅ Q.obj X` canonically, via
  `DerivedCategory.quotientCompQhIso : quotient ⋙ Qh ≅ Q`.

## Definition 1 (Ext groups, Stacks 06XQ / Definition 13.27.1)

For `X, Y` objects of `D(A)` and `i : ℤ`,
  `Ext^i_A(X, Y) = Hom_{D(A)}(X, Y[i])`.
For cochain complexes `X, Y` (objects of `K(A)`), read `X, Y` as their images in
`D(A)` under the localization functor `Q`, so that
  `Ext^i_A(X, Y) = Hom_{D(A)}(Q(X), Q(Y)[i])`.

## Definition 2 (Injective resolution, Stacks 013I / Definition 13.18.1)

An injective resolution of a cochain complex `Y` is a quasi-isomorphism
`f : Y → I` of cochain complexes, where `I` is bounded below
(`I.IsStrictlyGE n` for some `n : ℤ`) all of whose terms `I.X j` are injective
objects of `A`.

## Definition 3 (Projective resolution, Stacks 0644 / Definition 13.19.1)

A projective resolution of a cochain complex `X` is a quasi-isomorphism
`g : P → X` of cochain complexes, where `P` is bounded above
(`P.IsStrictlyLE m` for some `m : ℤ`) all of whose terms `P.X j` are projective
objects of `A`.

# Main Statement(s) — Stacks Tag 06XR (Lemma 13.27.2)

- Statement 1: given an injective resolution `f : Y → I`, there is a *canonical*
  bijection of Hom-sets
    `Hom_{D(A)}(Q(X), Q(Y)[i]) ≅ Hom_{K(A)}(X, I[i])`,
  induced by `f`. We render this canonical identification by exhibiting the
  explicit canonical map `Hom_{K(A)}(X, I[i]) → Hom_{D(A)}(Q(X), Q(Y)[i])`
  (`canMapOfInjectiveResolution`, built from `f`) and proving it is a bijection
  (and, packaging the same content, an `Equiv`).
- Statement 2: given a projective resolution `g : P → X`, there is a *canonical*
  bijection of Hom-sets
    `Hom_{D(A)}(Q(X), Q(Y)[i]) ≅ Hom_{K(A)}(P[-i], Y)`,
  induced by `g` (`canMapOfProjectiveResolution`).

## Notes on Interpretation

The Stacks text writes `Ext^i = Hom_{K(A)}(...)`, but the two sides are Hom-sets
in different categories (`D(A)` and `K(A)`). The `=` denotes the canonical
identification induced by the resolution; we render it as a *canonical*
bijection. Rather than merely asserting that *some* bijection exists, we exhibit
the explicit canonical map induced by the resolution `f` (resp. `g`) and assert
it is bijective; we also package this as an `Equiv` returned by a `def`.

The canonical map in part (1) is: apply `Qh` to a homotopy class
`α : X ⟶ I[i]`, identify `Qh(X) = Q(X)` and use that `Qh` commutes with the
shift to land in `(Q I)[i]`, then transport along the isomorphism
`Q(Y) ≅ Q(I)` induced by the quasi-isomorphism `f` (i.e. compose with the
inverse of `(Q f)[i]`). Part (2) is dual, using `(Q g)⁻¹` and the
shift-adjunction identification `Hom_D((Q P)[-i], Q Y) ≅ Hom_D(Q P, (Q Y)[i])`.

The boundedness hypotheses, together with degreewise injectivity (resp.
projectivity), are exactly what make `I` K-injective (Stacks 05TG,
`CochainComplex.isKInjective_of_injective`) and `P` K-projective (Stacks 064B,
`CochainComplex.isKProjective_of_projective`); these are the properties used in
the proof via `CochainComplex.IsKInjective.Qh_map_bijective` (resp.
`CochainComplex.IsKProjective.Qh_map_bijective`).

We phrase `Ext^i` through the derived category directly (as in Definition
13.27.1) to handle arbitrary cochain complexes, rather than the narrower
`CategoryTheory.Abelian.Ext` which is defined only for objects of `A` itself.
-/

open CategoryTheory

namespace ExtByResolutions

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

-- Main Definition(s)

-- Canonical maps induced by the resolutions

-- Main Statement(s)

end ExtByResolutions

end

end
