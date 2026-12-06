# Spherical transfer at unramified nonsplit places

`CyclicInductionUnramifiedNonsplitTestsStatement` concerns a Galois extension of
number fields `E/F` and a finite place `p` of `F` with a unique place `w` of `E`
above it. Write `K` and `L` for the completions at `p` and `w`. The statement
assumes the field fundamental lemma `CyclicInductionFundamentalLemmaStatement`
as a premise. It further assumes the following:

- `E/F` is cyclic of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`), and
  `θ` is the automorphism of `L` that `σ` induces at the unique place
  (`uniquePlaceCompletionAutEquiv`);
- the ranks satisfy `r + 1 = (m + 1) l`, and `r + 1` is smaller than the residue
  characteristic of `p`;
- `w` has ramification index one over `p`.

The caller supplies a character `κ : Kˣ → Circle` of the full multiplicative
group of `K` whose kernel is the norm group `N_{L/K}(Lˣ)`. The caller also
supplies a `K`-basis `b` of `L` that identifies the integers of `L` with the
integral coordinate vectors. Finally the caller supplies a unit `e₀` of the
integers of `L` (nonzero, integral, with integral inverse) satisfying
`θ e₀ = (-1)^((m + 1)(l - 1)) e₀`. The sign matters: it makes the transfer
factor's resultant times `e₀` lie in the lower field, as in Henniart–Herb §3.2.

With the canonical topologies of the `p`-adic models of `K` and `L`, the
conclusion is a complex algebra homomorphism `B` from the spherical Hecke
algebra of `GL(r + 1, K)` to that of `GL(m + 1, L)`. It satisfies the expanded
Euler-polynomial Satake condition `IsUnramifiedInductionHeckeHom`, and for
these fixed `κ`, `b` and `e₀` every spherical test `φ` is κ-matching with
`B φ` (`AreKappaMatching`). On the lower side the test is precomposed with the
inverse rank reindexing `(m + 1) l = r + 1`, and the spherical Haar measure is
pushed forward by the same reindexing. On the upper side the measure is the
spherical Haar measure of `GL(m + 1, L)`. The unit test is included, since `B`
is unital. This is the inert-place application of Waldspurger's fundamental
lemma in Henniart–Herb §7.8.

`cyclicInductionUnramifiedNonsplitTests` proves the statement. The tower model
presents `L` as a completion algebra over the same `p`-adic field as `K`.
`isCyclicAlgebra_uniquePlace` shows that the local generator `θ` has the global
degree. The completed valuation rings agree with the unit balls in the
canonical `p`-adic models, so the basis hypothesis gives the integral-basis
condition. Multiplicativity applied to `e₀` and its integral inverse gives
absolute value one. Ramification index one gives equal absolute ramification
indices in the two models (`ramificationIndex_eq_of_ramificationIdx_eq_one`).
The field fundamental lemma, applied with these data, the supplied character
kernel and the sign, gives the matching for `unramifiedInductionHeckeHom`.
