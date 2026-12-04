# The fibre of the descent with two special supercuspidal places

The module `Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtSpecialPlacesStatement`
defines the proposition `CyclicStableCuspidalDescentFibreAtSpecialPlacesStatement` and does not
prove it. Its universe parameters are `u uV uW`, as in
`CyclicStableCuspidalDescentAtSpecialPlacesStatement`.

It describes all cuspidal classes below a `σ`-stable class in the setting of the descent
statement of the package (page of `Langlands.TraceFormula.CyclicSpecialPlace`).

## The statement

The hypotheses are those of `CyclicStableCuspidalDescentAtSpecialPlacesStatement` (fields
`K L : Type u`, `σ`, `l` with `IsCyclicAlgebra σ l`, cyclic-shift split infinite places, a
`σ`-stable cuspidal `T` over `L` with unitary central character, special places `v₁ ≠ v₂` with
supercuspidal components of `T` at every place above them), together with a Hecke character `η`
of `K` with `η.HasNormKernel L`, placed after the hypothesis on the infinite places.

**Conclusion.** There is a cuspidal class `c : CuspidalOperatorRealization.IsoClass K r` such
that

1. `IsoClass.IsWeakBaseChangeOf T.isoClass c`;
2. for every `i < l` there is a class `c'` with `IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c'`
   (module `Langlands.Automorphic.FiniteOrderDeterminantTwist`): the twist of `c` by
   `ηⁱ ∘ det` exists;
3. a class `c'` over `K` satisfies `IsoClass.IsWeakBaseChangeOf T.isoClass c'` exactly when
   `IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c'` for some `i < l`.

These are the first three clauses of `CyclicStableDescentTCStatement` (module
`Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement`), with `l` in place of
`Module.finrank K L` (they are equal by `IsCyclicAlgebra σ l`).

**The distinctness clause is left out.** The fourth clause of `CyclicStableDescentTCStatement`
says that the twists `c ⊗ ηⁱ`, `i < l`, are pairwise distinct. Its argument needs the pole of the
Rankin–Selberg `L`-function of `T` against its contragredient and the multiplicity of a pair in
a cyclic weak base change, `CyclicWeakBaseChangePairMultiplicityStatement` (module
`Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityStatement`). The Library
states that statement in general universes without proof, and proves it for fields in `Type`
(`cyclicWeakBaseChangePairMultiplicityUniverseZero`). For `K L : Type` the distinctness follows
from that theorem applied to the pair `(c, c)` below `(T, T)`: the sum over `i < l` of the
number of classes `c ⊗ ηⁱ` equal to `c` is one. This module states the fibre in one universe
`u` and leaves the clause out.

## Instances and related statements

- With both special places non-split and `l` prime, the statement is the fibre of the descent of
  `CyclicStableCuspidalDescentAtNonsplitPlacesStatement`.
- Over totally complex fields the four clauses together are `CyclicStableDescentTCStatement`
  for classes with supercuspidal components above two special places.

This module contains none of these implications.

## How the statement can be proved

Clause 1 is the descent `CyclicStableCuspidalDescentAtSpecialPlacesStatement` (its existence
part), whose page gives the argument by the simple trace formulas. Clauses 2 and 3 then follow
from theorems that the Library proves; no further trace formula enters.

- **The extension.** `L/K` is Galois (`IsCyclicAlgebra.isGalois`, module
  `Langlands.BaseChange.CyclicNormDeterminant`), its Galois group has order `l` and contains `σ`
  of order `l`, so it is cyclic.
- **The powers of `η`.** By `cyclicNormKernelCharacter` (module
  `Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof`), `η` has order `l` and the Hecke
  characters of `K` trivial on norms from `L` are exactly `ηⁱ` with `i < l`. In particular `ηⁱ`
  has finite order (`HeckeCharacter.HasNormKernel.hasFiniteOrder`).
- **Clause 2.** For a character `χ` of finite order the class `IsoClass.determinantTwist c χ hχ`
  satisfies `IsFiniteOrderDeterminantTwist χ c (determinantTwist c χ hχ)`
  (`isFiniteOrderDeterminantTwist_determinantTwist`, module
  `Langlands.Automorphic.OperatorDeterminantTwistClasses`). Apply it with `χ = ηⁱ`.
- **Clause 3, "if".** `ηⁱ` is trivial on norms, so a determinant twist by it keeps the weak base
  change (`cuspidalWeakBaseChangeNormTwist`, module
  `Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeNormTwistProof`; Arthur–Clozel,
  Lemma III.6.3): at an unramified place the residue-degree power removes the scaling of the
  Satake parameters.
- **Clause 3, "only if".** If `T` is a weak base change of `c` and of `c'`, the lower spectral
  systems have the same residue-degree powers at almost all places
  (`CyclicStableDescentReduction.exists_sameResidueDegreePowers`, module
  `Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof`). By the fibre theorem
  `cyclicCuspidalFiber` (Arthur–Clozel, Theorem III.3.1, any cyclic degree), `c'` is the twist of
  `c` by a character `χ` trivial on norms, and `χ = ηⁱ` with `i < l` by
  `cyclicNormKernelCharacter`.

The argument therefore uses, besides the descent, only proved theorems. The inputs that the
Library does not contain are those of the existence part of the descent, listed on its page: with
both special places non-split, `TwistedSupercuspidalCuspFormMatchingStatement`, stated without
proof; with one split and one non-split special place, the assembly of the test functions; with
both special places split and `l ≥ 2`, the translation of Chebotarev's theorem into a place with
a single place above it. The supercuspidality clauses of the descent are not used here.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), registered as
`arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`; PDF page = printed page
+ 14): Chapter III, Theorem 3.1, printed p. 201; Theorem 4.2(d), printed p. 202; Lemma 6.3
(descent of a stable class in arbitrary cyclic degree, with its fibre).

The statement is derived: it is the description of the fibre in Arthur–Clozel, Theorem III.4.2(d)
and Lemma III.6.3, without the distinctness of the twists, for `σ`-stable cuspidal classes with
supercuspidal components above two special places. Neither source states it in this form.
