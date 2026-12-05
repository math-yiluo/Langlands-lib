# Conversions checked with derived functors abstracted

Module `Langlands.Tactic.OpaqueExpand`. It defines two elaborators in the namespace
`Langlands.Tactic` and proves no mathematics. It imports `Lean`.

## What the elaborators do

- `opaque_cast [c₁, …, cₙ] h` closes the main goal with the term `h`. The type of `h` must be
  definitionally equal to the goal.
- `opaque_app% [c₁, …, cₙ] e` elaborates the proof `e` without an expected type and returns it.

In both, the kernel checks the conversion (for `opaque_cast`) or the proof (for `opaque_app%`)
inside an auxiliary theorem. Some constants are parameters of that theorem. The kernel cannot
unfold a parameter, so the check never enters the construction of a derived functor.

The steps are as follows.

1. All local definitions (`let` variables) in the term and in the two types are replaced by their
   values (`inlineLetsAux`). Then the constants `cᵢ` are unfolded (`deltaExpand`) and the result
   is beta-reduced (`expandNamed`).
2. The parameters are selected by `opaqueSelection`. The base list `opaqueBase` contains
   `CategoryTheory.Functor.leftDerivedFunctor`, `leftDerivedUpperStarComp`,
   `leftDerivedUpperStarCompOfEq` and `pullbackSquareComparison`. A constant occurring in the
   expressions, or in the types of their free variables, is added when its type, after step 1,
   mentions a selected constant. The selection is closed under this rule and is ordered so that
   each constant comes after the selected constants of its type.
3. Each occurrence of a selected constant, and each free variable, becomes a parameter. The type
   of each parameter is expanded as in step 1, and earlier parameters are substituted into it
   (`opaqueConstants`, `opaqueLocals`, `withOpaqueArguments`). The auxiliary theorem
   (`castWithOpaqueExpand`, `applyWithOpaqueExpand`) is created with `mkAuxTheorem`, so the
   kernel checks it when it is added. It is then applied to the original constants and
   variables.

## Relation to `AbstractDefinitionalEquality`

`Langlands.Tactic.castWithOpaque` and `Langlands.Tactic.applyWithOpaque`
(module `Langlands.Tactic.AbstractDefinitionalEquality`) abstract a given list of constants. The
elaborators here differ in two ways.
- They unfold the constants `cᵢ` everywhere, including in the types of the abstracted constants.
  Without this, an abbreviation such as `pointStalkComplex`, which hides a derived functor in the
  type of an abstracted constant, makes the auxiliary theorem ill-typed.
- They compute the selection themselves.

As with `castWithOpaque`, a definition that has to be unfolded during the check, and whose body
contains a selected constant, must be among the `cᵢ`. Otherwise the auxiliary theorem does not
typecheck. An incorrect use therefore fails in the kernel and cannot produce an unsound proof.

## Uses

The finite-origin phase of the local Fourier transform uses these elaborators
(`Langlands.Correspondence.Laumon.OriginPhaseEquivariance`,
`Langlands.Correspondence.Laumon.OriginPhaseParts`). There they compare terms that come from
different elaborations of the same derived-category expressions, which differ in their category
instances and in their auxiliary proof terms.
