# Spherical insertion at an unramified inert place

## Statement

`CyclicInductionInertSphericalInsertionStatement` uses number fields `K` and
`L` in a common universe, with `L/K` Galois and cyclic of degree `l` with
generator `σ`. The finite place `p` of `K` has a unique place `w` of `L`
above it, of ramification index one. Let `Fᵥ` and `E𝓌` be the completions at
`p` and `w`. The lower rank `r + 1 = (m + 1) l` is strictly below the residue
characteristic of `p`.

Assume `CyclicInductionFundamentalLemmaStatement`. Supply a character `κ`
of the multiplicative group of `Fᵥ` with kernel the local norm group, a
basis `b` of `E𝓌` over `Fᵥ` that identifies the integers with integral
coordinate vectors, and an integral unit `e₀` satisfying
`θ e₀ = (-1)^((m + 1)(l - 1)) e₀`, where `θ` is the action of `σ` on `E𝓌`.

There is a complex algebra homomorphism `B` from the spherical Hecke
algebra of `GL(r + 1, Fᵥ)` to that of `GL(m + 1, E𝓌)`, each in its
canonical completion packaging. Every lower spherical test `φ` matches
`B φ` in the sense of `AreKappaMatching`. The matching uses the spherical
Haar measure on each side, with the upper measure formed in the tower
packaging. The lower test and measure are transported by rank reindexing.
If the lower spectrum's Euler denominator equals the upper spectrum's
Euler denominator with `X` replaced by `X^l`, their Satake characters
`ω` and `χ` satisfy `χ.comp B = ω`.

## Proof and provenance

`exists_sphericalHeckeTowerTransport` substitutes the equality of residue
primes and the equality of p-adic maps from `CompletionPadicTower`. The
resulting equivalence of spherical Hecke algebras is the reflexive algebra
equivalence after substitution. It therefore preserves test functions and
identifies the Satake character condition by composition.

`cyclicInductionInertSphericalInsertion` takes the induction homomorphism
and matching property from `cyclicInductionUnramifiedNonsplitTests` and
postcomposes with this equivalence. Pointwise equality of the upper tests
transports the matching condition on functions. Associativity of algebra
homomorphism composition transfers the Satake evaluation identity.

The local input is the unramified transfer and its Satake relation used
in Henniart–Herb, *Automorphic induction for GL(n)* (1995), §7.8. The
completion transport specializes that relation to the spherical algebras
used to evaluate characters of the actual local realizations.
