module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.SetTheory.Ordinal.Basic
public import StacksFrontier.Algebra.Homology.ShortComplex.InverseLimit
public import StacksFrontier.CategoryTheory.EssentiallyConstant.ProObject
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology of limits of inverse systems of complexes

Stacks, Homological Algebra, Section 12.31: the cohomology in degree 0 of the limit of a tower of
complexes of abelian groups, under Mittag-Leffler and essential-constancy hypotheses, is the limit
of the cohomologies (070E); and the limit of an ordinal-indexed inverse system of acyclic complexes
of abelian groups with surjective comparison maps is acyclic (0AAT).
-/

@[expose] public section

section

/-!
## Stacks tag 070E

Let `A^{-2}_i → A^{-1}_i → A^0_i → A^1_i` be an inverse system of complexes of abelian groups
indexed by `ℕᵒᵖ`. If `(A^{-2}_i)` and `(A^{-1}_i)` are Mittag-Leffler and the system `(H^{-1}_i)`
of cohomologies is essentially constant, then the cohomology in degree `0` of the limit complex
is the limit of the cohomologies `H^0_i`.

## Main results

* `isIso_comparisonHomologyLimit_of_isMittagLeffler`: the comparison map `comparisonHomologyLimit`
  is an isomorphism.
* `isMittagLeffler_of_shortExact`: Mittag-Leffler towers are closed under extensions.

## Proof outline

The cycles `(Z^{-1}_i)` are an extension of `(H^{-1}_i)` by the boundaries, a quotient of
`(A^{-2}_i)`, so they are Mittag-Leffler. They form the kernel of the boundary map
`A^{-1} → Z^0`, so two applications of Stacks 02N1 show that taking limits is exact on
`A^{-1} → Z^0 → H^0 → 0`. The limits of `(Z^0_i)` and `(H^0_i)` then form a left homology datum
for the limit complex, whose homology isomorphism is the comparison map.
-/

open CategoryTheory CategoryTheory.Limits

universe v w

/-- An essentially constant tower of abelian groups is Mittag-Leffler. -/
lemma isMittagLeffler_of_isEssentiallyConstantPro (F : ℕᵒᵖ ⥤ Ab.{v})
    (h : EssentiallyConstantPro.IsEssentiallyConstantPro F) : (F ⋙ forget Ab).IsMittagLeffler := by
  obtain ⟨c, i, s, hs⟩ := h
  rw [Functor.isMittagLeffler_iff_subset_range_comp]
  intro j
  obtain ⟨k, σ, τ, hτ⟩ := hs.cofinal j
  refine ⟨k, τ, fun l g y ⟨a, ha⟩ => ⟨c.π.app l (s (F.map σ a)), ?_⟩⟩
  have hc := ConcreteCategory.congr_hom (c.w (g ≫ τ)) (s (F.map σ a))
  have hτa := ConcreteCategory.congr_hom hτ a
  simp only [ConcreteCategory.comp_apply] at hc hτa
  simp only [← ha, Functor.comp_map, TypeCat.ofHom_apply]
  rw [hc, hτa]

namespace InverseSystemCycles

variable {A B C : ℕᵒᵖ ⥤ Ab.{v}}
variable (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)

end InverseSystemCycles

open InverseSystemCycles

namespace InverseSystemCycles

variable {A B C : ℕᵒᵖ ⥤ Ab.{v}}
variable (f : A ⟶ B) (g : B ⟶ C) (h : ∀ i, f.app i ≫ g.app i = 0)

end InverseSystemCycles

end

section

/-!
## Stacks tag 0AAT

Mittag-Leffler over ordinals: if every term `K_β` of an inverse system of
cochain complexes of abelian groups indexed by an ordinal `α` is acyclic, and
the comparison maps `K^n_β → lim_{γ < β} K^n_γ` are surjective for every `β`
and `n`, then the limit complex `lim_{β < α} K_β` is acyclic.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w w'

namespace OrdinalInverseSystem

variable {J : Type u} [LinearOrder J]

section Cone

variable {C : Type w} [Category.{w'} C]

end Cone

end OrdinalInverseSystem

namespace OrdinalInverseSystem

variable {J : Type u} [LinearOrder J]

end OrdinalInverseSystem

end
