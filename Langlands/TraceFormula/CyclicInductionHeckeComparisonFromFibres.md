# The Hecke comparison for cyclic induction from Satake-labelled fibres

`CyclicInductionHeckeComparisonFromFibresStatement` derives
`HasCyclicInductionCuspidalHeckeComparisonAt`, the input of
`cyclicInductionCuspidalTraceAssembly`, from data of the following form.

The setting is that of the assembly. `E/F` is cyclic of degree `l` with generator `σ`
(`IsCyclicAlgebra σ l`), and `w₁` is the only place of `E` above the finite place `v₁` of `F`.
The ranks satisfy `r + 1 = (m + 1) l`, and `P₁` is a presentation of the cuspidal realization
`T` of `GL_{m+1}` over `E`. The tests `x` are the regular elliptic κ-matching pairs at `v₁`
(`CyclicInductionRegularMatchingPair`). The data are:

- a finite set `S` of finite places of `F`. For `p` outside `S`, the Hecke algebra at `p` is
  the spherical Hecke algebra of `GL_{r+1}` over the completion at `p`;
- upper realizations `U i` with presentations `Q i` and lower realizations `Ξ j` with
  presentations `D j`, each family with injective isomorphism classes;
- characters `χ` of these Hecke algebras with Satake parameters `s`. At every `p` outside `S`,
  the upper parameters have the induced Euler polynomial of `Q i`, and the lower parameters
  have the Euler polynomial of `D j`. For each place `p` outside `S` and each Hecke element `h`
  at `p`, the values at `h` have a common bound over all upper and lower indices. Moreover one
  Hecke element `h'` at `p` satisfies `χ z p h' = conj (χ z p h)` simultaneously for every upper
  and lower index `z`;
- coefficients `a i · ordinary i x` and `d j · twisted j x` whose Hecke-weighted sums converge
  and agree up to one scalar `c`, for every test and every finite family of Hecke elements;
- a reference index `i₀` with `(U i₀).isoClass = T.isoClass` and with the Euler polynomials of
  `Q i₀` agreeing with those of `P₁` at almost all places;
- an orbit `o : Fin l → I`, with `U (o j)` the conjugate of `T` by `(σ^j)⁻¹`. The component of
  each `Q (o j)` at `w₁` is irreducible, and an admissibility proof of it is supplied. Each
  `a (o j) · ordinary (o j) x` is a common nonzero constant `a₀` times the trace, formed with
  that admissibility proof, of the upper test on this component;
- admissibility and κ-intertwiners `A j` of the lower components at `v₁` (read through the
  rank reindexing), with each `twisted j x` the twisted trace of the lower test against `A j`.

`cyclicInductionHeckeComparisonFromFibres` proves the statement. It applies
`cyclicInductionHeckeFibreExtraction` with the reference index `i₀`. Each orbit index lies in
the Hecke fibre of `i₀`. The fibre criterion of the extraction reduces this to the equality of
induced Euler polynomials at every place outside `S`, which `inducedEulerGaloisInvariance`
gives for the Galois-conjugate classes of `U i₀` and `U (o j)`. The extraction gives cofinite
equality of induced Euler polynomials with `Q i₀` on the upper fibre. The almost-everywhere
agreement of `Q i₀` with `P₁` (`SameEulerPolynomials.eventually_above` and
`inducedEulerPolynomial_congr`) turns this into equality with `P₁`. The arithmetic weak
induction of the lower fibre from `Q i₀` becomes weak induction from `P₁` by
`IsArithmeticWeakInductionOf.of_sameEulerPolynomials`. The remaining components of the
comparison are the supplied data restricted to the two fibres.

This packages the separation step of Henniart–Herb, *Automorphic Induction for GL(n)*,
§§8.10–8.13, for the assembly.
