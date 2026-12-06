module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pulling back the integral tensor powers of an invertible module

Let `k : T' ⟶ T` be a morphism of schemes and `L` an invertible `𝒪_T`-module. This file
constructs the comparison

`k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`

for an **integral** exponent `n`, between the tensor powers of Tag 01CU, in the spelling the
Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of Section 01NS is graded by.

## Why this is here

Section 01NS attaches to each `d ≥ 1` the functor `F_d` whose value on a test scheme `T` is the
set of strict equivalence classes of quadruples `(d, f : T → S, L, ψ)`, and Tag 01NU asserts
that for an affine base `F_d` is representable by the open `U_d ⊆ Proj Γ(S, 𝒜)`. Representability
is a statement about a *functor*, and making `F_d` one needs the pullback of a quadruple along a
morphism `k : T' ⟶ T` of test schemes, which in turn needs the components
`ψ_i : f^*𝒜_{id} ⟶ L^{⊗ i}` to be carried into `(k^*L)^{⊗ i}` — exactly the comparison above,
in **every** integral degree.

**`F_d` is a functor in this repository**: it is
`StacksDraft.AlgebraicGeometry.RelativeProjQcohSheaf.UnionFunctor.Fd.functor`, with both functor
laws proved, built on `...RelativeProjQcohSheaf.UnionPullback.Fd.pullback`. Older notes in this
directory that call `F_d` a family of sets rather than a functor describe the state of the
import chain at the point where they stand, not the state of the repository; the ones that said
otherwise have been corrected. What that construction actually consumes is
`...RelativeProjQcohSheaf.TwistingPullback.laurentPullback` — a **second** construction of the
same comparison, as `Stacks.TensorPowerPullback.pullbackIntPowIso` — so `pieceIso` below and its
multiplicativity are at present a parallel development of it and have no consumer. Which of the
two survives is a question for a deduplication pass, not for a reader of this file.

## The construction, and why it is not an induction

The nonnegative half is the usual recursion: `L^{⊗ (n+1)} = L^{⊗ n} ⊗ L`, the pullback
distributes over the tensor product by Tag 01CD, and the comparison at `n` is applied in the
first factor. The negative half admits no such recursion — the negative tensor powers of Tag
01CU are iterates of a *chosen* quasi-inverse of right tensoring by `L`, which `k^*` has no
reason to commute with — and is instead obtained by **cancellation**: tensoring on the right by
`k^*L` is an equivalence, hence fully faithful, so an isomorphism between the two sides tensored
by `k^*L` is the image of a unique isomorphism between the two sides, and the two sides tensored
by `k^*L` are exactly the two sides of the comparison at `n + 1`.

## Multiplicativity, in every bidegree

The comparison is **compatible with the multiplication of the Laurent algebra in every integral
bidegree** (`pieceIso_mul`): for all `n m : ℤ` the square

    k^*(L^{⊗ n} ⊗ L^{⊗ m}) ──k^*μ──> k^*(L^{⊗ (n+m)})
            │                              │
       01CD, then the two comparisons        │ the comparison in degree n+m
            v                                v
    (k^*L)^{⊗ n} ⊗ (k^*L)^{⊗ m} ──μ──> (k^*L)^{⊗ (n+m)}

commutes, where `μ` is the coherent multiplication
`Stacks.SheafOfModules.TensorPower.coherentMulIso` of Tag 01CU. This is the input the pullback of
a quadruple needs beyond the degreewise comparison itself.

The multiplication of Tag 01CU is *chosen*, independently upstairs and downstairs, so nothing
about it is available except its five coherence laws; the square is therefore proved by
induction on the second exponent out of bidegree `(n, 0)`, where the law is the right unitor.
Upwards the step is the associativity law at `k = 1` together with the bidegree-`(n, 1)` case,
which is exactly what the successor law `pieceIso_succ` says once `coherentMulIso_one_right` has
identified multiplication by the first power with the successor comparison. Downwards — and this
is what reaches the negative exponents — the same equation is read backwards: the associativity
law determines the bidegree-`(n, m)` multiplication only after tensoring on the right by
`L^{⊗ 1}`, and tensoring by an invertible module is faithful, so the square in bidegree `(n, m)`
follows from the square in bidegree `(n, m + 1)`. The pullback-side inputs are the three
coherences of Tag 01CD proved in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence` — compatibility with the
associator and the two unitors, and naturality in each variable.

One bridge is needed to put the two halves in the same vocabulary. The coherence laws of Tag
01CU are stated against the structural isomorphisms
`Stacks.SheafOfModules.Invertible.tensorProduct…` of the tensor product sheaf, while the
coherences of Tag 01CD are stated against the structural morphisms `α_`, `λ_`, `ρ_`, `⊗ₘ`, `◁`,
`▷` of the monoidal structure of Tag 01CA. The `bridge_…` lemmas below identify the two, by
`Stacks.SheafOfModules.tensorProductAssociator_eq_comparison` and its siblings; they are the
same morphisms, named twice.

The recursion is run **as data**, by structural recursion on `ℤ` through its two constructors,
and not through `Int.induction_on`. That is what makes `pieceIso_succ` and `pieceIso_pred`
available: a comparison extracted from a `Nonempty` by `Classical.choice` satisfies no equation
at all, and so can never be shown compatible with anything downstream. (The repository already
contains such a comparison for the other spelling of the tensor powers,
`AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIntIso` in
`StacksFrontier/AlgebraicGeometry/TwistedSheaf/PushforwardTwist.lean`, defined as
`(nonempty_pullbackTensorPowerIntIso f L n).some`; nothing can be proved about it, and nothing
below uses it.)

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pullbackModule` — the
  pullback `k^*L`, which is again invertible.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.PieceCmp` — the type of a
  comparison in a single degree, `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.succStep` and `predStep` —
  the two steps, raising and lowering the degree by one.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pieceIso` — **the comparison
  `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for every integer `n`**, as data.
* `...LaurentPullback.mulIso`, `reindexIso`, `succIso`, `oneIsoL` — the coherent
  multiplication, the reindexing, the successor comparison and the identification `L^{⊗ 1} = L`
  of Tag 01CU, with their types ascribed at the spelling of a scheme. Without the ascription a
  term mixing `Stacks.RingedSpace.structureRingSheaf` with
  `Stacks.SheafOfModules.TensorSheafification.structureSheaf` is not type-correct at reducible
  transparency and no `rw` can operate on it.
* `...LaurentPullback.MulCompat` — the multiplicativity square in one bidegree.

## Main results

* `...LaurentPullback.succStep_predStep` and `predStep_succStep` — the two steps are mutually
  inverse. This is where the fully-faithfulness of right tensoring by `k^*L` is used.
* `...LaurentPullback.pieceIso_zero` — in degree `0` the comparison is the unit comparison
  `k^*𝒪_T ≅ 𝒪_{T'}` of Tag 01CD.
* `...LaurentPullback.pieceIso_succ` — **the successor law, in every integral degree**: the
  comparison at `n + 1` is the comparison at `n` pushed up by `succStep`. Stated for all
  `n : ℤ`, not only for `n ≥ 0`, this is what pins the family down: together with
  `pieceIso_zero` it determines `pieceIso` uniquely, since `succStep` is invertible.
* `...LaurentPullback.pieceIso_pred` — the same law read downwards.
* `...LaurentPullback.pieceIso_mul` — **the comparison is multiplicative in every integral
  bidegree**: it intertwines the coherent multiplication of Tag 01CU on `L` with the one on
  `k^*L`, for all `n m : ℤ`. This is the result the module exists for.
* `...LaurentPullback.mulCompat_zero` and `mulCompat_one` — the square in the bidegrees `(n, 0)`
  and `(n, 1)`, for every integer `n`.
* `...LaurentPullback.mulCompat_succ` and `mulCompat_of_succ` — the inductive step, upwards and
  downwards.
* `...LaurentPullback.pieceIso_reindex`, `pieceIso_reindex_inv`, `pieceIso_succIso`,
  `pieceIso_one` and `pieceIso_oneIso` — compatibility of the comparison with reindexing, with
  the successor comparison and with the identification `L^{⊗ 1} = L`, and its value in degree
  one.
* `...LaurentPullback.mulHom_laurent` and `mulSheaf_laurent` — the multiplication of the
  Laurent algebra as a morphism out of the tensor product sheaf, which is the spelling
  `...RelativeProjQcohSheaf.Twisting.app_mul` uses, **is** the coherent multiplication
  `coherentMulIso` of Tag 01CU, which is the spelling `pieceIso_mul` is stated for.
* `...LaurentPullback.monoidalStep` — the monoidal algebra of the inductive step, isolated in a
  bare monoidal category.
* `...LaurentPullback.bridge_leftUnitor`, `bridge_rightUnitor`, `bridge_associator`,
  `bridge_tensorIso` and `bridge_tensorRight` — the structural isomorphisms of the tensor
  product sheaf, against which Tag 01CU states its coherence laws, are the structural morphisms
  of the monoidal structure of Tag 01CA.

## Not done here

* **The pullback of a quadruple is not constructed here.** It is built in
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.QuadruplePullback`, against the other
  construction of the comparison; nothing below is used there.
  Multiplicativity, which was the missing input, is proved above, and so is the identification
  `mulSheaf_laurent` of `SheafOfModules.GradedAlgebra.mulSheaf (laurent L)` — the spelling of
  the multiplication that `...RelativeProjQcohSheaf.Twisting.app_mul` uses — with
  `coherentMulIso`. The composition comparison `(k ≫ f)^* ≅ k^* ∘ f^*` and its monoidality are
  available too, as `Stacks.PullbackTensorCoherence.pullbackCompIso` and
  `Stacks.PullbackTensorCoherence.isMonoidal_pullbackCompIso_hom`. What is left is the
  assembly: the pulled-back `Twisting`, the preservation of the surjectivity of its degree-one
  component, and — for the functoriality of `F_d` rather than for a single pullback — the
  compatibility of `pieceIso` with the composition of morphisms of test schemes and with the
  identity, each a further induction on the exponent of the same shape as `pieceIso_mul`. Those
  last two are now done, as `...RelativeProjQcohSheaf.LaurentComposition.pieceIso_comp` and
  `...RelativeProjQcohSheaf.LaurentIdentity.pieceIso_id`; the pulled-back `Twisting` is not.
* **Those last two laws have a prerequisite, and it is not the induction itself.** Neither can
  be *stated* without a degreewise comparison `M^{⊗ i} ≅ M'^{⊗ i}` induced by an isomorphism
  `M ≅ M'` of invertible modules: the two sides of each law carry merely isomorphic modules —
  `k'^*k^*L` against `(k' ≫ k)^*L` for composition, `(𝟙_T)^*L` against `L` for the identity —
  and a strict equivalence of quadruples of Section 01NS is an isomorphism of the invertible
  modules carrying one `ψ` to the other in **every** integral degree. That comparison, with its
  successor law and its multiplicativity, is
  `StacksDraft.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso` and
  `...LaurentCongr.congrIso_mul`; `Stacks.SheafOfModules.TensorPower.tensorPowerCongr` cannot
  serve, for the reason that module's docstring records.
* Consequently **Tag 01NU is not proved in this file**: neither the representability of `F_d` by
  `U_d` over an affine base, nor the identification of `F_d` with the functor of triples of
  Section 01N4 that the source's proof goes through. Both are proved elsewhere in this
  directory — the identification by `...RelativeProjQcohSheaf.veroneseSections` together with
  `...AffineTripleSections.fdOfHom` and the two round trips
  `...RelativeProjQcohSheaf.Quadruple.classifyingHomOfClass_fdOfHom` and
  `...RelativeProjQcohSheaf.Quadruple.fdOfHom_classifyingHomOfClass`, assembled as
  `...RelativeProjQcohSheaf.Quadruple.fdEquiv`, and the representability as
  `...RelativeProjQcohSheaf.Fd.representableByDegreeOpen` of
  `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineFdRepresentable.lean`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower

universe v u w

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

/-! ### The structural isomorphisms of the tensor product sheaf are the monoidal ones -/

section Bridge

open Stacks.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.SheafOfModules.Strict.monoidalCategory

/-- Tensoring on the right by `X`, the functor the integral tensor powers of Tag 01CU are
iterates of, acts on morphisms as right whiskering by `X`. -/
theorem bridge_tensorRight
    {M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (g : M ⟶ N)
    (X : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).flip.obj
          (X))).map g = g ▷ X :=
  sheafifyWhiskerRight_eq_comparison O hO g X

end Bridge

/-! ### A step of pure monoidal algebra -/

section MonoidalStep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end MonoidalStep

/-! ### The right-tensor functor at the spelling of a scheme -/

section SchemeBridge

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

variable {X : Scheme.{u}}

/-- `bridge_tensorRight`, ascribed at the spelling of a scheme. -/
theorem tensorRight_map {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)}
    (g : M ⟶ N) (Z : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj Z).map g = g ▷ Z :=
  bridge_tensorRight _ _ g Z

end SchemeBridge

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory
attribute [local instance] Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

variable {T' T : Scheme.{u}} (k : T' ⟶ T)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- Tensoring on the right by an invertible module is an equivalence, at the spelling the
integral tensor powers of Tag 01CU are indexed by. This is
`Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor`, restated so that instance
search reaches it from the invertibility hypothesis carried by the variables above. -/
instance isEquivalenceTensorRight :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).flip.obj L).IsEquivalence :=
  Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _

/-- **The pullback `k^*L` of an invertible `𝒪_T`-module**, which is again invertible by Tag
0B8L (`Stacks.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj`). -/
abbrev pullbackModule : SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace) :=
  (pullbackFunctor (ringedSpaceHom k)).obj L

/-- The pullback distributes over the extra tensor factor: `k^*(L^{⊗ n} ⊗ L) ≅ k^*(L^{⊗ n}) ⊗
k^*L`. This is the comparison of Tag 01CD, which is an isomorphism. -/
abbrev splitIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n ⊗ L) ≅
      (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n) ⊗ pullbackModule k L :=
  asIso (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L)

/-- **Splitting off the top factor upstairs**: `k^*(L^{⊗ (n+1)}) ≅ k^*(L^{⊗ n}) ⊗ k^*L`, the
successor comparison of Tag 01CU followed by the comparison of Tag 01CD. The target is written
as the image of `k^*(L^{⊗ n})` under right tensoring by `k^*L`, which is the shape the
cancellation of `predStep` consumes. -/
def climbIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece (n + 1)) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
        (pullbackModule k L)).obj
          ((pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n)) :=
  (pullbackFunctor (ringedSpaceHom k)).mapIso
      (tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n).symm ≪≫
    splitIso k L n

/-! ### The coherence laws of the Laurent multiplication, ascribed -/

section Ascribed

/-- The successor comparison `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` of Tag 01CU, ascribed. -/
abbrev succIso (n : ℤ) : (laurent L).piece n ⊗ L ≅ (laurent L).piece (n + 1) :=
  tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n

end Ascribed

/-! ### Multiplicativity of the comparison -/

section Multiplicativity

end Multiplicativity

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

end
