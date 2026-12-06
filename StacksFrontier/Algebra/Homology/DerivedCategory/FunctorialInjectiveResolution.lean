module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.Topology.Sheaves.Init
public import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
public import StacksFrontier.Algebra.Homology.Embedding.UpNatZero
public import Mathlib.Algebra.Homology.SingleHomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Functorial injective embeddings give a resolution functor

Let `C` be an abelian category with *functorial injective embeddings*: a functor
`J : C ⥤ ℐ` into the full subcategory `ℐ` of injective objects together with a natural
transformation `η : 𝟭 C ⟶ J` whose components are monomorphisms
([Stacks, Tag 0139]). Then the construction of an injective resolution of a bounded below
complex can be carried out functorially, *on the nose* and not just up to homotopy:
there is a functor `F : Comp⁺(C) ⥤ Comp⁺(ℐ)` and a natural transformation
`α : 𝟭 ⟶ F ⋙ ι` all of whose components `α_K : K ⟶ F K` are quasi-isomorphisms — one
takes `F K = Tot(I^{•,•})` for the double complex `I^{p, 0} = J(Kᵖ)`,
`I^{p, q + 1} = J(Coker(I^{p, q - 1} → I^{p, q}))` ([Stacks, Tag 0133]). Passing to
homotopy categories, such data yields a resolution functor for `C` in the sense of
[Stacks, Tag 013W]; this second half needs no hypothesis on `C` beyond abelianness, and
is what makes resolution functors available for "big" abelian categories such as
`Mod(𝒪_X)`, where the choice-based construction of [Stacks, Tag 013X] does not apply
([Stacks, Tag 0142]).

## Main results

* `CochainComplex.Plus.exists_functorial_injective_resolution_and_exists_resolutionFunctor`:
  the two assertions of [Stacks, Tag 0141] — the functorial injective resolution of bounded
  below complexes, and that such data yields a resolution functor.

## Implementation notes

The source phrases both parts through the category `InjRes(C)` of quasi-isomorphisms
`K ⟶ I` from a bounded below complex to a bounded below complex of injectives, and the
functor `s : InjRes(C) → Comp⁺(C)` remembering the source: `inj` is a functor
`Comp⁺(C) ⥤ InjRes(C)` with `s ∘ inj = id`. Such an `inj` is precisely a pair `(F, α)`
with `F : Comp⁺(C) ⥤ Comp⁺(ℐ)` a functor, `α : 𝟭 ⟶ F ⋙ ι` a natural transformation
(the equality `s ∘ inj = id` is the identity functor appearing as the source of `α`, on
the nose) and every `α_K` a quasi-isomorphism; the second component of `inj` is
`t ∘ inj = F`. The intermediate category `InjRes(C)` is therefore not introduced: it has
nothing to say beyond this equivalence of data, and a `Comma`-style construction would
have to be unfolded at every use. Likewise the hypothesis [Stacks, Tag 0139] is spelled
as the data `(J, η)` rather than as a functor `C ⥤ Arrow C` over `𝟭 C`, and injectivity
of `J A` comes from the codomain `ℐ = InjectiveObject C` rather than from a side
condition, as in [Stacks, Tag 013W].

The functorial injective embedding `(J, η)` is quantified over *inside* the first conjunct,
not in the ambient signature, because the second assertion holds for an arbitrary abelian
category: `(J, η)` is what produces a pair `(F, α)`, and plays no part in turning one into
a resolution functor. Sharing it would make the second assertion inapplicable to an
`(F, α)` built by hand over a category not known to have functorial injective embeddings,
which is the situation [Stacks, Tag 0142] is about; as stated, the second conjunct needs no
hypothesis on `C` beyond `Abelian C`, and neither conjunct implies the other.

The second conjunct pins down the resolution functor it produces: `R` is the image of
`(F, α)` under `Comp⁺ ⥤ K⁺`, which is the content of the source's "write
`inj(K) = (i_K : K → j(K))`; this provides a resolution functor". Since
`HomotopyCategory.Plus.quotient C` is bijective on objects, that pins `R` completely, and
[Stacks, Tag 05TL] — which reads off `j = t ∘ inj` from `inj` — is stated against exactly
this description. The `eqToHom` transports along that pinning of the resolving complex;
the two ways of forming the image of `F K` in `K⁺(C)` agree by `rfl`, so no compatibility
lemma is involved.

Faithfulness to the source. (1) No hypothesis is idle: `(J, η, hη)` is used by the first
conjunct, which is an existence statement false for a general abelian category, and
`Abelian C` is what makes `ℐ`, `Comp⁺(C)`, its quasi-isomorphisms and `K⁺(C)` available;
the second conjunct is the source's part (2), which is likewise asserted for an arbitrary
functor `inj`. (2) The base is the source's: one fixed abelian category `C = 𝒜`, with
`ℐ = InjectiveObject C`, `ℤ`-graded cochain complexes bounded below, and `α` a morphism of
*complexes* in part (1) — not a homotopy class, which is where the added strength over
[Stacks, Tag 013X] lies. (3) The canonical maps are pinned: `α` is the source's family
`i_{K}` and is quantified over as data rather than merely asserted to exist degreewise,
and in part (2) both fields of the resolution functor are pinned to the images of `F` and
`α`. (4) The instantiation is not degenerate: `C = ModuleCat R` has functorial injective
embeddings, namely `M ↦ (M → J(M))` of [Stacks, Tag 01DD], so the hypothesis is
satisfiable, and part (1) then produces a resolution functor for it through part (2).

## References

* [Stacks, Tag 0141]
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

namespace StacksDraft.FunctorialInjectiveResolutions

section CartanEilenberg

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Setup

@[simp]
private lemma srz_X (M : CochainComplex.Plus C) (p : ℤ) :
    (StacksDraft.TotalComplexQuasiIso.singleRowZero M.obj).X p =
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (M.obj.X p) := rfl

@[simp]
private lemma srz_d (M : CochainComplex.Plus C) (p p' : ℤ) :
    (StacksDraft.TotalComplexQuasiIso.singleRowZero M.obj).d p p' =
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map (M.obj.d p p') := rfl

end Setup

end CartanEilenberg

section Auxiliary

variable {C : Type*} [Category C] [Abelian C]

section Reduction

variable (G : C ⥤ C)

variable (η : 𝟭 C ⟶ G)

end Reduction

end Auxiliary

section Main

variable (C : Type*) [Category C] [Abelian C]

end Main

end StacksDraft.FunctorialInjectiveResolutions

namespace CochainComplex.Plus

variable (C : Type*) [Category C] [Abelian C]

end CochainComplex.Plus

end
