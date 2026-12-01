# Harris Proposition 4.8 with Theorem 1.2 with multiplicity — the singleton branch

The targets are `Langlands.Global.Harris.Proposition48MultiplicitySingletonBranchStatement`
and its totally complex (TC) form `Proposition48MultiplicitySingletonBranchTCStatement`
(`Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`), at
universes `uF` for the problem and `uV` for carriers. They are the singleton branch of
the induction of Harris (1998), Proposition 4.8, in the form that applies Harris's
Theorem 1.2 with multiplicity (`Harris1998Theorem12CuspidalMultiplicityStatement`,
after Henniart 2001, §5.5). The problems `Q` are:

- *auxiliary-valid* (`Q.IsAuxiliaryValid`): the one-place hypotheses of the induction
  at the parity `[Q.E' : Q.E] − 1`. Among them, `Q.ξ` is conjugate inverse, relatively
  regular and algebraic after the norm twist of parity `[Q.E' : Q.E] − 1`;
- *spaced* (`Q.IsSpaced`): the maximal totally real subfield of `Q.E` has even degree
  over `ℚ`, and the weights of `Q.ξ` at distinct places of `Q.E'` above the same
  archimedean place of `Q.E` are at distance at least two. The even real degree is a
  hypothesis of Theorem 1.2 with multiplicity, and the descent step uses it to apply
  that theorem.

The data are a prime cyclic step `Q.E ⊆ D ⊆ Q.L` with one Mackey double coset and, for
every coset, an actual child with an untwisted solution. The conclusion is
`Q.HasSolution`.
[Targets](../../Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.md)

## The decomposition

The route has three layers, each a Lean statement.

1. **Named-input reduction.**
   `Proposition48MultiplicitySingletonBranchTCReductionStatement` takes seven
   inputs and concludes the unchanged TC target. Apart from the inputs, its route
   uses proved Library results for child normalization, arithmetic transport,
   Galois stability, complex-place parameters and conjugate self-duality (see the
   route below). `Proposition48MultiplicitySingletonBranchOfTCStatement` passes from
   the TC target to the unrestricted one. The proved theorems
   `cuspidalSpectralRigidityTC` and `proposition48IsobaricInvarianceTC` supply the
   TC target's rigidity and isobaric-invariance premises, and the unrestricted
   `CyclicStableDescentStatement` specializes to its TC form
   `CyclicStableDescentTCStatement`.
   [Reduction](../../Langlands/Global/Arithmetic/HarrisProposition48MultiplicitySingletonReductionStatement.md)
2. **Conditional assembly.**
   `Proposition48MultiplicitySingletonBranchTCOfBaseChangePremisesStatement` and
   `Proposition48MultiplicitySingletonBranchOfBaseChangePremisesStatement` conclude the
   two targets from the two base-change premises below alone. They follow from the
   reduction, the proved `cyclicWeakBaseChangeComplexPlaceReductionTC`, and proofs of
   the five inputs of the reduction that are not base-change premises.
   [Assembly](../../Langlands/Global/Arithmetic/HarrisProposition48MultiplicitySingletonBaseChangePremisesStatement.md)
3. **The descent step.** The first input of the reduction,
   `Proposition48MultiplicitySingletonDescentSelectionTCStatement`, is derived by the
   proved `proposition48DescentMultiplicityReduction` from five inputs (Henniart 2001,
   §§5.9–5.12): `HenniartTwistingCharacterStatement`,
   `Proposition48DescentTheorem12TwistStatement`,
   `Proposition48DescentRestrictionCharactersStatement`,
   `Proposition48DescentPairPoleStatement` and `Proposition48DescentUntwistStatement`.
   `Proposition48DescentTheorem12TwistReductionStatement` reduces the second of these
   to the totally complex cyclic stable descent (Arthur–Clozel, Lemma III.6.3), which
   is a premise of the descent step itself (Harris 1998, proof of Lemma 1.6; Henniart
   2001, §5.9 and §5.11). The section on the descent step below traces its
   determinant twists.
   [Descent reduction](../../Langlands/Global/Arithmetic/HarrisProposition48DescentMultiplicityReduction.md),
   [twist reduction](../../Langlands/Global/Arithmetic/HarrisProposition48DescentTwistReductionStatement.md)

## The seven inputs of the reduction

| Input | Content | Source |
| --- | --- | --- |
| `Proposition48MultiplicitySingletonDescentSelectionTCStatement` | a stable conjugate self-dual Mackey constituent with unitary central character, whose descents have regular highest weight and are supercuspidal at `Q.Ps.v`, has a descent weakly inducing `Q.ξ` | Henniart 2001, §§5.9–5.12 |
| `RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement` (B5r, TC) | for `E/F` cyclic of prime degree with `F` totally complex, and two distinct finite places `v ≠ v'` of `F` each with a unique place above: a cuspidal `S` over `F` with unitary central character, whose weak base change has one spectral presentation supercuspidal at both places above, has a supercuspidal component at `v`. The reduction uses the conclusion at `v = Q.Ps.v`, with `v'` its conjugate | derived; proposed proof by the twisted simple trace formula: Arthur–Clozel I.2.5 (the split-place formula, which the proof must extend to the two non-split places) and I.2.8–2.12; the local descent of σ-stable supercuspidal classes (interface E2 of the B5r Markdown); the fibre statement, Arthur–Clozel III.3.1, with Henniart–Lemaire II.6.11 and the related fibre argument of II.6.12 |
| `CyclicPrimeIsobaricBaseChangeTCStatement` | unitary isobaric base change in prime cyclic degree, TC base | Arthur–Clozel III.4.2(c) |
| `CyclicWeakBaseChangeComplexPlaceTCStatement` (B7, TC) | cyclic weak base change and weak induction respect complex-place parameters | derived from Arthur–Clozel III.5.1 |
| `IsobaricHeckeComplexPlaceParameterTCStatement` | complex-place parameters of an isobaric sum of Hecke characters | derived; rests on constituent recovery, Jacquet–Shalika 1981, Theorem 4.4 |
| `Proposition48AuxiliaryChildComplexParametersStatement` | a child solution has the complex-place parameters induced from its character | derived application of base change along the prime tower: Harris 1998, Lemma 1.6 and Proposition 4.8; Arthur–Clozel III.4.2(c), III.5.1 |
| `Proposition48InducedParameterRegularHighestWeightStatement` | if `ξ` is conjugate inverse, relatively spaced and algebraic after the norm twist of parity `[Q.E' : Q.E] − 1`, every cuspidal class over `Q.E` with the complex-place parameters induced from `ξ` has regular highest weight | Henniart 2001, §5.5, hypothesis (ii) of Théorème 5.5, and §5.10; Harris 1998, p. 195, for the parity `n − 1` of automorphic induction; computation in its Markdown |

The parity in the last row matters in even rank `n = [Q.E' : Q.E]`. There a
conjugate-inverse `ξ` that is algebraic after the twist of parity `n − 1` has odd
weights, so the exponents of the induced parameters lie in `(n − 1)/2 + ℤ`, which is
half-integral. The highest weight subtracts the matching half-integral shift, so it is
integral; it is strictly decreasing because the spacing puts the exponents at distance
at least two. Plain algebraicity of `ξ` would be a different condition.

The regular highest weight of the descents comes from their complex-place parameters,
not from the child: a solution of the child is only regular algebraic. The parameters
come from the isobaric clause of B7 through the child-parameter statement, because the
child is a weak induction along a tower of base changes whose intermediate stages need
not be cuspidal. The restricted form `RestrictedCyclicWeakBaseChangeComplexPlaceStatement`
has only cuspidal clauses and does not give them.

## The two base-change premises

The conditional assembly keeps two statements of Arthur and Clozel (1989) as
hypotheses. This route does not prove them.

- `CyclicPrimeIsobaricBaseChangeTCStatement`, the TC form of III.4.2(c). In the source,
  (c) is proved by lifting each cuspidal constituent with (a) or (b), as the case may
  be, and taking the parabolic induction of the lifts. The result is again induced
  from cuspidal. Its uniqueness comes from III.(2.4) (printed p. 200; Jacquet–Shalika
  1981, Theorem 4.4), which recovers the cuspidal data up to conjugacy from the Hecke
  matrices at almost every place. Since unitary induction gives irreducible
  representations, a representation induced from cuspidal is determined by its
  cuspidal data, so (2.4) identifies any two lifts (printed p. 206). This
  constituentwise construction of (c) is separate from the induction on rank, which
  proves (a) and (b). Parts (a) and (b) are proved by induction on `n`,
  assuming all parts of the theorem in lower rank (printed pp. 203–206). The identity
  (17.8) at the end of Chapter II (printed p. 198), between the discrete parts of the
  trace formula of `GL(n, 𝔸_F)` and the twisted trace formula of `GL(n, 𝔸_E)`, with
  Theorem 3.1, gives a weak lift. Comparing poles at `s = 1` of Rankin–Selberg
  L-functions (Lemma 4.3) then shows that it has the stated form. The Library
  reduces the TC statement to unitary singleton lifts and Euler constituent recovery
  (`cyclicPrimeIsobaricBaseChangeTC_of_singletons`,
  `Langlands/Automorphic/Unramified/CyclicPrimeIsobaricBaseChangeTCAssembly.lean`).
- `CyclicStrongBaseChangeSupportStatement`, the consequence of III.5.1 (strong base
  change at every place) on supercuspidal support and archimedean parameters. The
  route uses it only through B7: `cyclicWeakBaseChangeComplexPlaceReductionTC` derives
  the TC form of B7 from it.
  [Strong base change](../../Langlands/Automorphic/Unramified/CyclicStrongBaseChangeSupportStatement.md)

## Route of the reduction in brief

The Markdown of the reduction gives each step with the Lean results used.

1. **The child.** Take the child at the identity coset. The Mackey space is a
   singleton, so the child has the rank of `Q`: `[R.E' : R.E] = [Q.E' : Q.E]`. Its
   parity normalization at `[Q.E' : Q.E] − 1` is therefore trivial.
   `proposition48SingletonChildNormalization` gives `ν = 1` and an untwisted solution
   of the child.
2. **Transport.** Transport the solution to a conjugate self-dual Mackey constituent
   `Π` over `D`, supercuspidal at the place above the auxiliary place
   (`proposition48MackeyChildTransport`, with the arithmetic-comap lemmas).
3. **Stability.** `proposition48SingletonMackeyGaloisStableTC`, with the target's
   rigidity and isobaric-invariance premises, makes `Π` stable under `Gal(D/Q.E)`.
   `conjugateSelfDualUnitaryCentralCharacter` gives it a unitary central character.
4. **The descents.** Every weak descent `c` of `Π` to `Q.E` then has:
   - a unitary central character (`weakBaseChangeUnitaryCentralCharacter`);
   - a supercuspidal component at `Q.Ps.v`. One presentation of `Π` is supercuspidal
     at the unique places of `D` above `Q.Ps.v` and above its conjugate
     (`conjugateSelfDualSupercuspidalConjPlace`,
     `cuspidalAllLocalIrreduciblePresentationExistence`), and B5r applies to it;
   - the complex-place parameters induced from `Q.ξ`, from the child parameters, the
     second clause of the Mackey transport, the first clause of B7 and
     `proposition48SingletonInducedParameter`;
   - hence regular highest weight, by the regular-highest-weight input.
     `Q.IsAuxiliaryValid` supplies its conjugate inversion and its algebraicity after
     the norm twist of parity `[Q.E' : Q.E] − 1`, and `Q.IsSpaced` its relative
     spacing.
5. **Selection.** The descent step selects a descent `c` weakly inducing `Q.ξ`. By
   step 4, `c` is regular algebraic and supercuspidal at `Q.Ps.v`.
   `weakInductionConjugateInverseSelfDualTC` makes it conjugate self-dual, so it
   solves `Q`.

## The descent step and its determinant twists

The proof of `proposition48DescentMultiplicityReduction`, with the argument of the
twist reduction, runs as follows. Let `S` be the stable conjugate self-dual Mackey
constituent over `D` of rank `n = r + 1`, with unitary central character, all of whose
descents have regular highest weight and a supercuspidal component at `Q.Ps.v`. The
descent step assumes `1 ≤ r`. The reduction supplies it, with `n = [Q.E' : Q.E] ≥ 2`:
`S` is weakly induced from a field of degree `[Q.E' : Q.E]` over `D`, and
`Q.E' ≠ Q.E` because the normal closure `Q.L` contains `D`, of prime degree over
`Q.E`.

1. **Descents.** Choose a generator `σ` of `Gal(D/Q.E)` and a character `η` of `Q.E`
   with norm kernel `D` (`cyclicNormKernelCharacter`). The stable-descent premise
   gives a descent `c` whose twists `c ⊗ (η^i ∘ det)`, `i < [D : Q.E]`, are exactly
   the weak descents of `S`. Fix a descent `S₀`.
2. **Finite correction** (Harris 1998, proof of Lemma 1.6; Henniart 2001, §5.9). The
   conjugate contragredient of `S₀` is again a descent, hence equal to
   `S₀ ⊗ (η^k ∘ det)` for some `k`. Since `η^k` is trivial on norms from the CM
   extension `D`, `cmNormKernelRealFactor` writes it as `η₀ ∘ N_{Q.E/Q.E⁺}` for a
   character `η₀` of the maximal totally real subfield `Q.E⁺` that has finite order
   and is trivial at the archimedean places (`η₀.atInfinity = 1`).
   `cmFiniteRealCharacterExtension` takes these two conditions and gives a character
   `α` of `Q.E` of finite order with `α · αᶜ = η₀ ∘ N = η^k`. This is Harris's
   extension from the real subfield, which also uses the triviality of the real
   character at the archimedean places. The twist
   `T₀ = S₀ ⊗ (α ∘ det)` is conjugate self-dual. Because `α` has finite order, `T₀`
   keeps the regular highest weight and the supercuspidal component at `Q.Ps.v` of
   `S₀`. This is `Proposition48DescentTheorem12TwistStatement` with `ψ = α`.
3. **Parity.** In even degree, Henniart (2001), §5.11, twists further by the norm
   pullback of the character `φ` of §5.12 to make the descent algebraic in his
   normalization. Here every descent already has regular highest weight, as
   established in the reduction from the algebraicity of `ξ` after the norm twist of
   parity `[Q.E' : Q.E] − 1`. So the finite twist `α` suffices in both parities. The
   descent reduction still takes `HenniartTwistingCharacterStatement` as an input and
   passes its `φ` to the twist statement; the proof of the twist reduction does not
   use it.
4. **Theorem 1.2 with multiplicity.** The Library states it in a strengthened form,
   `Harris1998Theorem12CuspidalMultiplicityStatement`: Henniart's statement (§5.5)
   with three added hypotheses, namely even real degree, a supercuspidal component
   and regular highest weight. `proposition48DescentMultiplicityReduction` applies it
   to `T₀` over `Q.E`, in rank `n = r + 1 ≥ 2`, with `E₀` the maximal totally real
   subfield of `Q.E` and `K₀ = Q.K₀`, and supplies its hypotheses. `Q.E` is CM and is
   the compositum of `E₀` and `Q.K₀` (`realIntermediateField_sup_eq_top`), and `E₀`
   has even degree over `ℚ` (`Q.IsSpaced`). `T₀` is conjugate self-dual, has regular
   highest weight and is supercuspidal at `Q.Ps.v`, whose residue characteristic
   splits in the imaginary quadratic field `Q.K₀` (`Q.IsAuxiliaryValid`). The theorem
   gives, for every `ℓ` and `ι : ℂ ≅ ℚ̄_ℓ`, an integer `a ≥ 1` and a semisimple
   `ℓ`-adic representation `R` of rank `a n` with
   `L(R_v, s) = L(T₀_v, s + (n − 1)/2)^a` at almost every `v`.
5. **Restriction characters** (§5.10, first part). There are `a ≥ 1` and exponents
   `i_1, …, i_a < [D : Q.E]` such that, at almost every place, the `a`-th power of
   the Euler polynomial of `T₀` is the product of the Euler polynomials weakly
   induced from `ξ · ((α η^{i_k}) ∘ N_{Q.E'/Q.E})`. The twist by `α` is an `ℓ`-adic
   character because `α` has finite order.
6. **Pair pole** (§5.10, second part, printed p. 181). Henniart works with a complex
   semisimple representation `Σ_T` that has almost everywhere the L-factors of the
   `ℓ`-adic representation. It is a fixed twist tensored with a sum of `a` characters
   `χ_i` trivial on norms. From his identity (*) he deduces that
   `L(Σ_T ⊗ Σ_T^∨, s)` has a pole of order `a²` at `s = 0`, in his normalization,
   which is possible only if all `χ_i` are equal. The
   argument below is the same, with partial automorphic Euler products at `s = 1`
   (the normalization of Arthur–Clozel III.(2.1)–(2.3), printed p. 200). By step 5,
   at almost every place the spectrum of `T₀` counted `a` times is the union of the
   spectra induced from the characters `χ_k = ξ · ((α η^{i_k}) ∘ N_{Q.E'/Q.E})`. Pair
   each side with its dual. On the left, the `a`-fold sum of `T₀` paired with the
   `a`-fold sum of its dual gives `L^S(T₀ × T₀^∨, s)^{a²}`. Since
   `L^S(T₀ × T₀^∨, s)` has a simple pole at `s = 1`, the left side has a pole of order
   exactly `a²`. On the right, the ordered pair `(k, l)` contributes the partial
   L-function of the pair of representations induced from `χ_k` and `χ_l`. This
   factor has at most a simple pole at `s = 1` when `i_k = i_l`, and none otherwise:
   in Henniart's argument the induced representations are irreducible on restriction
   to `D` and pairwise distinct for distinct exponents. So the pole order of the right
   side is at most the number of ordered pairs `(k, l)` with `i_k = i_l`. This upper
   bound needs no nonvanishing of the factors without a pole. The two sides are the
   same function, so `a²` is at most the number of such pairs. That number is at most
   `a²`, with equality only if all `i_k` are equal. Hence all `i_k` equal one exponent
   `i`. Then the Euler identity of step 5 says that the `a`-th power of the Euler polynomial of `T₀` is the `a`-th
   power of the Euler polynomial induced from `ξ · ((α η^i) ∘ N)`. Two complex
   polynomials with constant term `1` whose `a`-th powers agree are equal, so the two
   Euler polynomials agree at almost every place. Hence `T₀` is a weak automorphic
   induction of `ξ · ((α η^i) ∘ N)`.

   In the Library, `proposition48DescentPairPoleReduction` derives
   `Proposition48DescentPairPoleStatement` from three limit statements on logarithms
   of partial Euler products as the real variable tends to `1` from above
   (`Langlands/Global/Factors/SpectralPairLogLimitStatement.lean`). These are
   hypotheses of that reduction. Its counting of limits replaces the pole orders, and
   the base change `S` of `S₀` replaces the irreducibility on restriction to `D`.
7. **Untwisting** (§5.10, end). Twisting by a character `χ` of `Q.E` multiplies the
   weakly induced character by `χ ∘ N`. So the twist of `S₀` by `η^{−i}` weakly
   induces the original `ξ`. It is again a descent of `S`, because `η` is trivial on
   norms from `D`. This is the descent the step selects.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998): Lemma 1.6 (printed pp. 188–189); the parity `n − 1` of
  the twist for automorphic induction (printed p. 195); Proposition 4.8 and its proof
  (printed pp. 201–203).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
  Bordeaux 13 (2001): §5.5 (printed pp. 178–179) and §§5.8–5.12 (printed
  pp. 180–182); §5.10 treats odd degree and §5.11 even degree.
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of
  the trace formula*, Ann. of Math. Stud. 120 (1989): Chapter I, Lemmas 2.5–2.12
  (printed pp. 14–19); Chapter II, identity (17.8) (printed p. 198); Chapter III,
  §2, properties (2.1)–(2.4) of Rankin–Selberg L-functions after Jacquet and Shalika
  (printed p. 200), Theorem 3.1 (printed p. 201), Theorem 4.2 (printed pp. 202–203),
  the proof of its
  parts (a)–(c) (printed pp. 203–206) with Lemma 4.3 (printed p. 204), Theorem 5.1
  (printed pp. 212–213), Lemma 6.3 (printed p. 217).
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.6.11 (printed p. 127) and
  II.6.12 (printed p. 128).
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981): Theorem 4.4 (printed p. 809).
