# Local trace factorization on an irreducible cuspidal summand (proof)

Module `Langlands.TraceFormula.GroupSchemeCuspidalLocalTraceFactorizationProof` contains one
theorem:

- `Langlands.TraceFormula.groupSchemeCuspidalLocalTraceFactorization :
  GroupSchemeCuspidalLocalTraceFactorizationStatement.{u}`, with the universe `u` left free.

The statement is in the module of the same name
([statement page](GroupSchemeCuspidalLocalTraceFactorizationStatement.md)). Let `P` be a
nonzero complete subspace of the group-scheme cuspidal space `S`. Assume `P` is invariant under
the right action `πc` of `G(𝔸_F)` and has no closed invariant subspaces other than `⊥` and `P`.
Let `v` be a finite place. The statement then gives an irreducible admissible representation `ρ`
of `G(F_v)` on a `Type u` carrier. Its character splits off the traces of the integrated action
on `P` of test functions `f(g) = f_v(g_v) f^v(g)` (part 1). Its twisted character
`tr (ρ(f_v) ∘ A_v)` splits off the traces on `P` of the compressions of `R(f) ∘ I_Θ` (part 2).

## The proof

The proof uses one theorem of the Library,
`Langlands.TraceFormula.groupSchemeCuspidalIsotypicTraceFactorization` (module
`Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`). It proves
`GroupSchemeCuspidalIsotypicTraceFactorizationStatement`
([statement page](GroupSchemeCuspidalIsotypicTraceFactorizationStatement.md)). That statement
has the same binders and the same hypotheses on `P` as the target. For each such `P` it gives
`V`, `ρ` and `hρ : IsAdmissible ρ` with `ρ.IsIrreducible` and four further clauses:

- (0) a nonzero linear map `j₀ : V → S` with range in `P` and
  `j₀ (ρ y x) = πc (ofPlace F G (.inr v) y) (j₀ x)`;
- (0') isotypy: every smooth irreducible representation of `G(F_v)` with a nonzero map of
  this kind into `P` is isomorphic to `ρ`;
- (1) and (2), which have the same Lean text as parts 1 and 2 of
  `GroupSchemeCuspidalLocalTraceFactorizationStatement`.

The two statements are word for word the same apart from the clauses (0) and (0'). The
target is the strengthening with these two clauses forgotten.

In Lean, the proof introduces the binders of the target statement, including the `let`-bound
`S` and `πc`, the summand `P` and its three hypotheses `P ≠ ⊥`, invariance and irreducibility.
It applies `groupSchemeCuspidalIsotypicTraceFactorization` to the same explicit arguments
`F G hPD hG T i hi I e hc v μv ν P`, and to the three hypotheses. The instance arguments are found
from the introduced instance binders. The result is destructured into
`V, _, _, ρ, hρ, hirr, -, -, huntw, htw`, dropping clauses (0) and (0'). Then
`⟨V, _, _, ρ, hρ, hirr, huntw, htw⟩` closes the goal. The `let`s inside the clauses (`RPf`,
`IΘ`, `Rf`, `BP`) are the same in both statements, and no unfolding or conversion is needed. The
theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

- `Langlands.TraceFormula.GroupSchemeCuspidalLocalTraceFactorizationStatement`: the statement
  proved.
- `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`:
  `groupSchemeCuspidalIsotypicTraceFactorization`, which carries all of the analytic content.
  Its proof composes `Langlands.TraceFormula.groupSchemeCuspidalLocalOccurrence`, a nonzero
  `G(F_v)`-equivariant map from an irreducible admissible `ρ` into `P`, with
  `Langlands.TraceFormula.IsotypicTrace.cuspidalIsotypicTraceFactorization_of_exists_occurrence`.
  The latter turns such an occurrence into clauses (0), (0'), (1) and (2) for the same `ρ`
  ([proof page](GroupSchemeCuspidalIsotypicTraceFactorizationProof.md)).

## Correspondence with the sources

The analytic content of the target is in `groupSchemeCuspidalIsotypicTraceFactorization`. The
sources below are those that the statement pages of the target and of its isotypic
strengthening cite for it.

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), registered
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`. The Proposition of
  II.6.5 (printed pp. 121–122, PDF pp. 129–130) factors the global twisting operator `I_σ(Π)` on a
  `σ`-stable cuspidal `Π ≅ ⊗'_v Π_v` as a tensor product of local normalized operators
  `I_σ(Π_v)`. With it the twisted trace in the comparison of II.6.6 (1) (printed p. 123, PDF
  p. 131) becomes a product of local twisted traces. Part 2 of the target gives this splitting at
  one finite place `v`. The operator `Av` on the local factor plays the role of the local
  operator at `v`, and `C fw` collects the contribution away from `v`. Part 1 is the untwisted
  analogue.
- J. R. Getz and H. Hahn, *An introduction to automorphic representations*, 2024, registered
  `getz-hahn-2024-automorphic-representations`. Theorem 3.10.2 (printed p. 97) gives that
  `G(F_v)` is of type I. Proposition 5.3.8 and Theorem 5.3.9 (printed p. 141) relate unitary and
  smooth irreducibility and give admissibility of the smooth vectors of an irreducible unitary
  representation of a nonarchimedean reductive group.
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed., 2015, registered
  `folland-2015-abstract-harmonic-analysis-second`. Theorem 7.17 (printed p. 237) describes
  the unitary dual of a product with a type I factor through outer tensor products.

The Getz–Hahn and Folland results enter the argument on the statement page: the unitary
representation on `P` is a Hilbert tensor product `π_v ⊗̂ π^v` and `ρ` is the representation on
the smooth vectors of `π_v`. The Lean proof of `groupSchemeCuspidalIsotypicTraceFactorization`
takes a different route, as its proof page describes. It uses neither the type I property nor a
Hilbert tensor product. It uses the compactness of the cuspidal convolution operators and
obtains `ρ` inside an eigenspace, for a nonzero eigenvalue, of a convolution operator away from
`v` that commutes with `G(F_v)`. It then decomposes `P` into a Hilbert sum of closures of
occurrences of `ρ`, with the algebraic Schur lemma for the admissible irreducible `ρ`. The present
module adds no mathematics to that proof: it only forgets the clauses (0) and (0').
