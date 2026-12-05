# Kernel-cheap conversion proofs by explicit congruence

Module `Langlands.Tactic.KernelCongr`, namespace `Langlands.Tactic.KernelCongr`. It defines the
tactics `assoc_kernel_congr`, `hkapply` and `kexact`, their helper functions, the wrapper
`natApp` and the lemma `comp_congr`, and proves no other mathematics. It imports
`Mathlib.CategoryTheory.Functor.Category`.

## The problem

Two presentations of the same morphism, object or proposition built from derived functors can be
definitionally equal and yet expensive for the kernel to identify. Lean's kernel decides a
conversion `x ≡ y` recursively. When `x` and `y` are applications of the same projection
function, such as `NatTrans.app`, `Functor.obj` or `CategoryStruct.comp`, whose structure
arguments are not syntactically equal, it may reduce both sides before it compares the
arguments. For derived functors and their comparison isomorphisms this reduction goes down to
the category and monoidal structures of the module categories involved, and can exceed every
reasonable heartbeat limit. Typical differences that trigger it:

- a composite written as `(F ⋙ G).obj X` on one side and as `G.obj (F.obj X)` on the other;
- implicit arguments (categories, instances, functors) of a projection written differently on the
  two sides, for instance after a definition is unfolded;
- one constant written through an abbreviation on one side and directly on the other, for
  instance a scheme written as `Spec R` on one side and through a definition reducing to it on
  the other.

The tactics below build proofs whose kernel check compares arguments pairwise and unfolds a
definition only where the head constants of the two sides differ. They never decide anything
themselves: every step is an `Eq.refl`, `HEq.refl`, `proof_irrel`, `proof_irrel_heq` or
`cast_heq` term, a congruence lemma or an `Eq.mp`, and the kernel checks the resulting term when
the declaration that uses the tactic is added to the environment. If a step is wrong, the
declaration fails to type-check.

## `natApp` and `assoc_kernel_congr`

`natApp α X` is `α.app X` as a regular definition. The kernel compares the arguments of two
applications of `natApp` before it unfolds them, which is what is wanted when the arguments are
definitionally equal at small cost but the full projections are not.

`mkKernelCongr x y` proves `x = y` for definitionally equal morphisms `x` and `y`. At two
composites it uses `comp_congr` on the two pairs of factors. At two components `NatTrans.app`
it passes through `natApp`: `x = natApp … = natApp … = y`, each step by `rfl`. Elsewhere it uses
`rfl`.

`assoc_kernel_congr` closes a goal `a ≫ b ≫ r = t` by `Category.assoc` and
`mkKernelCongr ((a ≫ b) ≫ r) t`. It is used where a definition, once unfolded, is a composite
`a ≫ b ≫ r` and a lemma states it as `(a ≫ b) ≫ r` with the components of natural
transformations written with other implicit arguments.

## The heterogeneous congruence `kH`

`kH x y` proves `HEq x y` for definitionally equal terms `x` and `y`, typed with their inferred
types:

- equal terms: `HEq.refl`;
- after removing metadata and head β-redexes, by `HEq.trans` with `rfl` steps;
- proofs: `proof_irrel_heq`;
- `cast h a` on either side: `cast_heq` and recursion on `a`;
- applications of the same constant to the same number of arguments: the `hcongr` lemma of the
  constant (`mkHCongrWithArityForConst?`), with `HEq` proofs of the pairs of arguments obtained
  by recursion. Where the congruence lemma asks for an equation, the heterogeneous proof is
  turned into one by `eq_of_heq`; it does not do so elsewhere, so that the kernel only compares
  types that already occur in typing `x` and `y`. If the constant is a projection function and
  the heads of the two structure arguments differ (and neither is `cast`), it first reduces the
  projections on both sides (`unfoldStep?`, which takes the field of the weak head normal form of
  the structure argument, or unfolds a definition);
- applications of different constants: one side is unfolded (`reachHead`, at most six steps)
  until its head is the other side's head, and the comparison continues;
- elsewhere: `HEq.refl` typed with the two types, checked by the kernel's own conversion.

Proofs are memoized in a cache keyed by the pair of terms, so a subterm shared by many positions
is compared once; a fuel parameter bounds the depth. `sortEq P T` turns the proof of `HEq P T`
for two types `P T : Sort v` into `P = T`.

## `kexact` and `hkapply`

`kexact e` closes a goal `G` with `e : P`, for `P` definitionally equal to `G`, by
`Eq.mp (sortEq P G) e`. The goal may be a proposition or a type; with a type goal of the form
`P = Q` and `e := Eq.refl P` it produces an equation between two presentations of a type, which
can then be used with `cast`.

`hkapply e using h₁, …, hₙ` closes the goal with the lemma `e` whose last `n` hypotheses are
filled by `h₁, …, hₙ`. The variables of `e` are metavariables assigned syntactically
(`passign`): the conclusion of `e` is matched with the goal and the types of the hypotheses with
the premises, along applications of the same constant, binders and sorts, and a metavariable is
assigned the first subterm it meets. All variables must be assigned this way. Each hypothesis is
then converted to the instantiated premise, and the instantiated conclusion to the goal, by
`Eq.mp` along `sortEq` (with one cache shared by all conversions). The whole proof is a single
term, so the kernel's caches are shared between the conversions.

## Use in the Library

`Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction` uses
`assoc_kernel_congr` to identify `localFourierStrictKernelIso` with a composite of three
factors, `hkapply` to apply the diagram chase `localFourierComparison_chase` to the exchange,
naturality and shift squares, and `kexact` to identify the type of the exchange of vanishing
cycles produced by `exists_chartVanishingTriangle_mapExchange` with
`LocalFourierChartExchange`.

The modules `Langlands.Tactic.AbstractDefinitionalEquality` and
`Langlands.Tactic.ExactModProofs` address the same cost of kernel conversions by other means:
the first abstracts selected constants into parameters of an auxiliary theorem, the second
compares two types that differ only at proofs.
