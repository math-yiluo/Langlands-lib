# The elliptic identity germ on inner forms of GL_n: an Euler–Poincaré route

This note fixes a route to the proposition
`Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement`.
That proposition is Rogawski's comparison of identity germs on inner forms of `GL_n`
(Rogawski 1983, Lemma 3.3, printed p. 177), stated on the Lie algebra. The route has four
blocks, (i)–(iv). For each block the note gives the statement form, the scope, the source,
the inputs it takes from the Library and the result that consumes it. It also records what the
Library's building and lattice-chain directories supply for this route and what they lack.

## The proposition and its reduction to two constants

`F` is a nonarchimedean local field of characteristic zero. `A ≅ M_n(F)` and `B ≅ M_m(D)` are
central simple `F`-algebras of reduced degree `n = md`, where `D` is a central division algebra
of index `d`. `T` is a field of degree `n` over `F`, embedded in both algebras, and `X ∈ A`,
`Y ∈ B` generate its images. The unit groups carry `reducedTraceUnitHaar F A ψ` and
`reducedTraceUnitHaar F B ψ`. This is the measure `|Nrd g|^{-n} dx`, where `dx` is self-dual
for `(x, y) ↦ ψ(Trd(xy))`; it is the normalization of Rogawski 1983, printed pp. 175–176. The
centralizers carry the image of one Haar measure `μ_T` on `Tˣ`. If the orbital integrals of
`f_A` at `t^{2k} X` and of `f_B` at `t^{2k} Y` agree for all large `k`, the proposition
concludes `f_A(0) = (-1)^{n-m} f_B(0)`. In Lean the dilated function is
`scalarDilation (t⁻¹ ^ (2 * k)) f`, which is `f(t^{2k} ·)` because
`scalarDilation s f X = f (s⁻¹ • X)`.

The Library's germ theory on the Lie algebra reduces this to one constant on each side. The
following combination of its results is a short argument and is not itself a Library
declaration:

- `exists_nilpotentGermDilationPolynomial` and `germDilationPolynomial_eq_of_eventually_eval_eq`
  (module `Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermDilationPolynomial`),
  `nilpotentGermExpansion` (module `NilpotentGermExpansion`) and `exists_nilpotentOrbitalDegree`
  (module `NilpotentOrbitalDegreeZero`), with the finiteness and spanning hypotheses of
  `nilpotentGermExpansion` supplied by `lieAlgebraNilpotentInvariantSpanReduction` and
  `lieAlgebraNilpotentOrbitalConvergence`, give, for each regular `X` and each `t` with
  `0 < |t| < 1`, a scalar `b_X` with the following property. For every test function `f`, the
  orbital integrals of `f(t^{2k} ·)` at `X` are, for large `k`, the values at `a^{-k}` of a
  polynomial whose constant coefficient is `b_X f(0)`. Here `a < 1` is the modulus of `t`
  (`distribHaarChar F t`), and the polynomial is unique.
- Hence, if those orbital integrals are eventually equal to a constant `c`, then `b_X f(0) = c`.

Suppose some test function `f_A` on `A` and some test function `f_B` on `B` satisfy two
conditions: their ray integrals are eventually equal to the same nonzero constant, and
`f_A(0) = (-1)^{n-m} f_B(0)`. Then `b_X f_A(0) = b_Y f_B(0) ≠ 0`, so `b_X ≠ 0` and
`b_Y / b_X = (-1)^{n-m}`. Now take tests `g_A`, `g_B` that satisfy the hypothesis of the
proposition. Their two polynomials agree at `a^{-k}` for all large `k`, so they are equal.
Comparing constant coefficients gives `b_X g_A(0) = b_Y g_B(0)`, and that is the conclusion.
The Euler–Poincaré functions below supply `f_A` and `f_B`.

## The route: Euler–Poincaré functions on the Lie algebra, built from hereditary orders

Let `G = Bˣ = GL_m(D)` with centre `Z = Fˣ`. The hereditary `𝔬_F`-orders `𝔄` of `B` are the
facets of the Bruhat–Tits building of `G`. A facet lies in the closure of another exactly when
its order contains the other's. The vertices are the maximal orders. The dimension of the facet
of `𝔄` is `e(𝔄) - 1`, where `e(𝔄)` is the number of maximal orders containing `𝔄`; this equals
the `𝔬_D`-period of its lattice chain. (The period of the underlying `𝔬_F`-chain, which is the
`e(𝔄)` of Bushnell–Fröhlich and Bushnell–Kutzko and the `LatticeChain.period` of the Library,
is `d · e(𝔄)`.) The stabilizer of the facet is the normalizer `𝔎(𝔄)`.
The lattice `𝔤_{σ,0}` of the facet is `𝔄` itself, and `𝔤_{σ,0+}` is the Jacobson radical
`𝔓(𝔄)`. Define

  `f_B = Σ_{𝔄 mod G} (-1)^{e(𝔄)-1} vol(𝔎(𝔄)/Z)^{-1} · 1_𝔄`,

a finite sum of indicator functions of compact open lattices, hence a Schwartz–Bruhat function
on `B`. Then:

1. `f_B(0) = c_B := Σ_{𝔄 mod G} (-1)^{e(𝔄)-1} vol(𝔎(𝔄)/Z)^{-1}`. This is the Euler–Poincaré
   constant of `G`, i.e. Serre's Euler–Poincaré measure on `G/Z` divided by the quotient measure
   `dg/μ_Z`. It is also the value at
   `1` of Kottwitz's Euler–Poincaré function on the group, in the form of Schneider–Stuhler 1997,
   §III.4 (printed p. 135).
2. Let `Y` be regular elliptic and integral over `𝔬_F`. Unfolding the orbital integral over the
   finitely many facets whose order contains `Y` gives
   `O_Y(f_B) = vol(T/Z)^{-1} · Σ_{𝔄 ∋ Y} (-1)^{e(𝔄)-1} = vol(T/Z)^{-1}`.
   Along the ray, `t^{2k} Y` is integral for large `k`. So the ray integrals of `f_B` are
   eventually `vol(T/Z)^{-1}`, the same constant for `A` and for `B`.
3. `c_A = (-1)^{n-m} c_B ≠ 0`.

**Why the orders and not their radicals.** The set of facets whose order contains `Y` is closed
under passing to faces, because a smaller facet has a larger order. It is therefore a finite
subcomplex, and its Euler characteristic is `1` (block (ii)). The set of facets whose radical
contains `Y` is closed under passing to larger facets instead, so its alternating count is not
an Euler characteristic. For `GL_2(F)`, take `Y = ϖ Y_0` with `Y_0 ∈ GL_2(𝔬_F)` generating the
integers of the unramified quadratic extension. The radical contains `Y` only at one vertex and
at the `q + 1` edges through it, so the count is `1 - (q + 1) = -q`. That count depends on `q`
and would not match across inner forms. So the lattices of the route are `𝔤_{σ,0} = 𝔄`.

**Why the Lie algebra and not the group form.** The group form is Kottwitz's function
`f_EP = Σ_σ (-1)^{dim σ} ε_σ vol(P_σ)^{-1} 1_{P_σ}`, whose regular elliptic orbital integrals are
computed in Schneider–Stuhler 1997, Lemma III.4.10 (printed p. 141). It brings three extra costs:

- orientation characters `ε_σ` and a Lefschetz count on fixed-point sets, in place of a count of
  the facets whose order contains `Y`;
- a comparison of germs at `1` in `G` with germs at `0` in `B`, which the Library's germ theory
  (stated on the Lie algebra) does not contain;
- Kottwitz's sign theorem for Euler–Poincaré measures of inner forms in general (Kottwitz 1988,
  Theorem 1, printed p. 631), in place of the explicit computation (iii).

The Lie-algebra function stays where the proposition and the germ theory live. Its supports
are lattices in `B`, so it is a Schwartz–Bruhat function by construction.

**Generality.** All four blocks are stated for `B = M_m(D)` with `D` any central division
algebra, `D = F` allowed, so that `A` and `B` are two instances of one treatment. They are not
stated for a general connected reductive group. That would need, for the Lie algebra, the
Moy–Prasad lattices `𝔤_{x,0}` of a building, convexity and contractibility of
`{x : Y ∈ 𝔤_{x,0}}`, and Kottwitz's sign theorem. The Library defines Moy–Prasad Lie lattices
for Kaletha–Prasad building data (`moyPrasadLie` in module
`Langlands.Geometry.Building.KPMoyPrasadLieLattices`, `lieFiltrationOnBuilding`), but at commit
`74567eb5` it contains no convexity or contractibility result for `{x : Y ∈ 𝔤_{x,0}}` and no
form of Kottwitz's sign theorem. For `GL_m(D)`, by contrast, every step is a statement about
`𝔬_D`-lattices.

## Measures

- On `B`: `dx` is self-dual for `ψ ∘ Trd`, `selfDualMeasure (pairingCharacter ψ
  (reducedTracePairing F B))`, and `dg = |Nrd g|^{-n} dx` is `reducedTraceUnitHaar F B ψ`. For
  `ψ` of conductor `𝔬_F`, `vol(M_m(𝔬_D)) = q^{-m² d(d-1)/2}` because the inverse different of
  `𝔬_D` is `𝔭_D^{1-d}` (Rogawski 1983, Lemma 3.1, printed p. 176). On units of reduced norm of
  absolute value `1`, `dg = dx`.
- On `Z = Fˣ`: one Haar measure `μ_Z`, the same for every inner form (Rogawski 1983, printed
  p. 177). The constants `c_A`, `c_B` are both proportional to `μ_Z(𝔬_Fˣ)`.
- Compatibility. The reduced trace form is `Ad`-invariant, and its discriminant is
  `(-1)^{n(n-1)/2}` in `Fˣ/Fˣ²` for `A` and for `B` (for a quaternion algebra `(a, b)` the form is
  `⟨2, 2a, 2b, -2ab⟩`). So an isomorphism `A ⊗ F̄ ≅ B ⊗ F̄` carries the self-dual measure of `A`
  to that of `B`: the measures are compatible in Kottwitz's sense. The comparison
  `c_A = (-1)^{n-m} c_B` of block (iii) is the instance for `GL_m(D)` of Kottwitz's theorem on
  Euler–Poincaré measures of inner forms; the sign is `(-1)^{q(G) - q(G')}` with `q` the split
  rank of `G/Z`. This is Kottwitz 1988, Theorem 1 (printed p. 631), applied to the adjoint
  group `G/Z`, whose connected centre is anisotropic: in the `p`-adic case `(-1)^{q(G)} μ_G` and
  `(-1)^{q(H)} μ_H` are compatible for an inner form `H`, where `μ` is the Euler–Poincaré measure
  and `q` the `F`-rank of the derived group. The route proves the instance by the explicit
  computation of block (iii) and does not use the general theorem.
- The measures are not Gross's canonical measures. For `ψ` of conductor `𝔬_F` they agree on
  the split side, where both give `GL_n(𝔬_F)` the volume `|GL_n(𝔽_q)| q^{-n²}`.
- On `T`: the given `μ_T`, the same on both sides. `vol(T/Z)` is formed with `μ_T` and `μ_Z`
  and cancels from the comparison.

## Block (i): hereditary orders of `M_m(D)` as facets

**Statement form.** Definitions with their basic properties, in a general directory
(`Langlands/Algebra/HereditaryOrder/`). Let `V = D^m` with `M_m(D)` acting on the left and `D` on
the right. An `𝔬_D`-chain is a strictly decreasing, periodic sequence of `𝔬_D`-lattices in `V`.
Its chain order is `{b : b L_i ⊆ L_i for all i}`, and a hereditary order is a chain order. The
statements are:

- two chains have the same order if and only if one is an index shift of the other;
- `e(𝔄)` equals the `𝔬_D`-period of its chain, and also the number of maximal orders
  containing `𝔄`;
- `𝔎(𝔄) ∩ ker(v_F ∘ Nrd) = 𝔄ˣ` and `[G : ker(v_F ∘ Nrd) · Z] = n`;
- every hereditary order is conjugate under `ker(v_F ∘ Nrd)` to exactly one of the `2^m - 1`
  orders containing the standard minimal order (the chamber).

**Scope.** `F` a nonarchimedean local field (any characteristic), `D` central of index `d`, `m ≥ 1`.

**Source.** Bushnell–Fröhlich 1985, §1.2, printed pp. 213–216: hereditary orders in
`End_D(V)`, Theorem (1.2.8) on printed p. 214 (bijection with `D`-chains up to shift), and the
normalizer on printed p. 215. Bruhat–Tits 1984 (classical groups), Theorem 2.11, printed
p. 283, identifies the building of `GL(V)` over `D` with the norms on `V`. This is the origin of
the facet language and is not formalized here.

**Library inputs.** `Langlands.BushnellKutzko.LatticeChain` provides `LatticeChain O K V`,
`LatticeChain.order`, `LatticeChain.period` and `LatticeChain.endFiltration`, for a commutative
`O` and a field `K`. An `𝔬_D`-chain is the `𝔬_F`-chain of its lattices, viewed in `V` as an
`F`-space, whose lattices are right `𝔬_D`-submodules. Its order in `B` is the chain order in
`End_F(V)` intersected with `End_D(V)`. `LatticeChain.exists_indexShift_of_order_eq` (module
`LatticeChainOrderIndex`) proves the shift statement for orders in `End_F(V)`. The statement
for orders in `End_D(V)` needs its own proof by the same argument with `D`-splitting bases.
`Langlands.Algebra.DivisionAlgebraNorm` and `Langlands.Shimura.Unitary.LocalDivisionLevels`
provide the norm on `D`, its integer ring and the unit group `𝔬_Dˣ`.

**Consumers.** Blocks (ii), (iii) and (iv).

## Block (ii): the facets whose order contains `Y` have Euler characteristic one

**Statement form.** Let `Y ∈ M_m(D)` be such that `F[Y]` is a field of degree `n` and `Y` is
integral over `𝔬_F`. Then the set of hereditary orders containing `Y` is finite and nonempty,
and `Σ_{𝔄 ∋ Y} (-1)^{e(𝔄)-1} = 1`. The second part is stated and proved for any nonempty set `P`
of `𝔬_D`-lattices that is closed under sums and under `L ↦ L ϖ_D` and has finitely many
`ϖ_D`-classes. The orders that count are those whose chain lies in `P`. The case at hand is
`P = {L : Y L ⊆ L}`.

**Proof plan (combinatorial; no topology).** Vertices are the `ϖ_D`-classes `[L]` of lattices
in `P`. A set of vertices spans a simplex when its representatives can be arranged as
`L_0 ⊋ L_1 ⊋ ⋯ ⊋ L_k ⊋ L_0 ϖ_D`. Simplices correspond to the orders whose chain lies in `P`,
and the complex is a flag complex. Fix `M ∈ P`. Each class has a unique *normalized*
representative `L`, with `L ⊆ M` and `L ⊄ M ϖ_D`. Put `δ(L) = min{j : M ϖ_D^j ⊆ L}`.

Remove vertices one at a time from a current set `W`. Keep the invariant that `W` contains
every class whose `δ` is below the maximum of `δ` on `W`. If that maximum is `0`, then `W = {[M]}`
and the sum is `1`. Otherwise, choose `v = [L] ∈ W` with `δ(L) = δ` maximal and `L` maximal under
inclusion among the normalized representatives in `W` with that `δ`. Put `L' = L + M ϖ_D^{δ-1}`.
This lattice lies in `P`, is normalized, and has `δ(L') < δ`, so `[L'] ∈ W` and `[L'] ≠ v`.

Every neighbour of `v` in `W` has a normalized representative `N` of one of two kinds:

- `L ⊋ N ⊋ L ϖ_D`. Then `δ(N) ≤ δ` gives `N ⊇ M ϖ_D^δ`, so `L' ⊋ N ⊇ L' ϖ_D`.
- `L ⊊ N ⊊ L ϖ_D^{-1}`. The maximality of `L` forces `δ(N) < δ`, so `N ⊇ L'`.

In both cases `[N]` is `[L']` or adjacent to it. So the link of `v` is a cone with apex `[L']`,
the simplices through `v` cancel in pairs, and removing `v` leaves the alternating sum unchanged.

For finiteness and nonemptiness: `𝔬_F[Y] L_0` is a `Y`-stable lattice for any lattice `L_0`. A
`Y`-stable `L` satisfies `ϖ_F^r 𝔬_E L ⊆ L ⊆ 𝔬_E L`, where `E = F[Y]` and
`ϖ_F^r 𝔬_E ⊆ 𝔬_F[Y]`. Up to `Eˣ` there are finitely many `𝔬_E ⊗ 𝔬_D`-lattices in `V`, by the
Jordan–Zassenhaus theorem over the complete discrete valuation ring `𝔬_E`. So the classes fall
into finitely many `Eˣ`-orbits, and each orbit is finite because `Eˣ / Fˣ 𝔬_F[Y]ˣ` is finite.

**Source.** This is the Lie-algebra counterpart of the compactness and contractibility of
fixed-point sets used for Kottwitz's function: Schneider–Stuhler 1997, printed pp. 140–141
(compactness of the fixed-point set of a regular elliptic element, before Lemma III.4.10), and
Kottwitz 1988, §2 (printed p. 635), where the fixed-point set of an elliptic semisimple element
is non-empty and contractible by Lemma 7.2 of his reference [17]. Schneider–Stuhler also cite
Rogawski 1981, Lemma 1, which this note does not consult. The cone argument above is internal. It replaces the convexity of `{x : Y ∈ 𝔤_{x,0}}` and the
contractibility of convex subsets of the building.

**Library inputs.** Block (i). At commit `74567eb5` the Library contains no Euler
characteristic of a finite complex and no contractibility result for buildings.

**Consumer.** Block (iv).

## Block (iii): the Euler–Poincaré constants of inner forms

**Statement form.** `c_B ≠ 0`. With `μ_Z` and `ψ` common to both sides,
`c_{M_n(F)} = (-1)^{n-m} c_{M_m(D)}`. For `ψ` of conductor `𝔬_F`, the explicit value is

  `c_{M_m(D)} = (-1)^{m-1} μ_Z(𝔬_Fˣ) q^{n(n+1)/2} / (n (q^n - 1))`.

A change of conductor multiplies both sides by the same factor, since `dim_F A = dim_F B`.

**Proof plan.** Let `G⁰ = ker(v_F ∘ Nrd)` and `Q = q^d`. Block (i) gives
`c_B = μ_Z(𝔬_Fˣ) / (n · vol(I)) · E_m(Q)`. Here `I` is the standard Iwahori subgroup and
`E_m(Q) = Σ (-1)^{|t|-1} / Π_i [m_i]_Q!`, summed over the nonempty subsets `t` of the `m`
vertices of the chamber, where `(m_i)` are the cyclic gaps of `t` and `[k]_Q!` is the
`Q`-factorial. Then:

- `[P_t : I] = Π_i [m_i]_Q!` follows by counting flags over the residue field of `D`;
- `vol(I) = q^{-m² d(d-1)/2} (Q-1)^m Q^{-m(m+1)/2}` follows from the measures above and
  `|GL_m(𝔽_Q)|`;
- `E_m(Q) = (-1)^{m-1} (Q-1)^m / (Q^m - 1)` is an identity of rational functions in `Q`. It was
  checked in exact rational arithmetic for `m ≤ 6` and `Q ∈ {2, 3, 4}`; this note records no
  proof. A proof can start by counting each cyclic subset `t` through the gap that contains a
  fixed vertex. This turns `E_m(Q)` into `Σ_j j / [j]_Q! · S_{m-j}`, where `S_k` is the
  alternating sum over linear compositions of `k`. Then use the `q`-exponential identity
  `S_k = (-1)^k Q^{k(k-1)/2} / [k]_Q!`.

The exponents combine to `q^{n(n+1)/2}` whatever `d` is, which gives the formula.

**Source.** Rogawski 1983, Lemma 3.1 (printed p. 176) for the volumes of maximal compact
subgroups under these measures. Rogawski 1983, Lemma 3.2 (printed p. 177) for the equality of
the Steinberg formal degrees of inner forms, which is the representation-theoretic form of the
identity `|c_A| = |c_B|`. Schneider–Stuhler 1997, §III.4 (printed p. 135), for the
Euler–Poincaré function whose value at `1` is `c_G`. The sign `(-1)^{m-1}` is the parity of the
split rank of `G/Z`, as in Rogawski 1983, Theorem 2.2 (printed p. 171).

**Library inputs.** Block (i). Mathlib's `Matrix.card_GL_field` gives `|GL_m(𝔽_Q)|`. The
measures are `reducedTraceUnitHaar` and `selfDualMeasure`, with the Fourier self-duality of the
measure on `B`.

**Consumer.** The proof of `InnerFormEllipticGermIdentityStatement`.

## Block (iv): orbital integrals of the Euler–Poincaré function

**Statement form.** Let `Y = i_B(b)` with `b` generating `T`, and let `Y` be integral. Let the
quotient measure `ν_B` be compatible with `reducedTraceUnitHaar F B ψ` and with the image of
`μ_T` (`IsCompatible`). Then the orbital integral of `f_B` at `Y` is `vol_{μ_T/μ_Z}(T/Z)^{-1}`,
and `f_B(0) = c_B`. Combined with the ray lemma, the identity germ constant along the ray is
`b_Y = (c_B · vol(T/Z))^{-1}`.

**Proof plan.** Write the orbital integral over `T\G` as a sum over the `G`-orbits of facets.
Each orbit contributes the measure of `{g : Y ∈ g 𝔄 g^{-1}}`, which is a finite union of double
cosets `T g 𝔎(𝔄)`. Then use `vol(T\T g 𝔎(𝔄)) = vol(𝔎(𝔄)/Z) / vol(T ∩ g 𝔎(𝔄) g^{-1} / Z)` and
count the finite `T/Z`-orbits on the facets containing `Y`. This gives
`vol(T/Z)^{-1} Σ_{𝔄 ∋ Y} (-1)^{e(𝔄)-1}`, which block (ii) evaluates. For `m = 1` there is one
facet, `𝔬_D`, and the statement reduces to the total mass of the compact quotient `T\Dˣ`.

**Source.** Schneider–Stuhler 1997, proof of Lemma III.4.10 (printed p. 141), for the unfolding
of the group form. The Lie-algebra form is internal. On the group, Kottwitz 1988, Theorem 2 and
Rogawski's corollary (printed p. 635), say that the identity germ is identically `1` on every
elliptic maximal torus when the centralizers carry Euler–Poincaré measures; the formula for
`b_Y` above is the Lie-algebra counterpart for the measures used here.

**Library inputs.** `orbitalDistribution` and
`orbitalDistribution_mem_invariantSupportedIn_of_isCompatible` (module
`Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution`), `IsCompatible` (quotient
integration), and `compactSpace_leftQuotient_divisionUnits` (module
`Langlands.JacquetLanglands.DivisionUnitCompactQuotient`) for `m = 1`.
`ellipticCentralizerCompact` (module
`Langlands.HarmonicAnalysis.UnitConjugation.EllipticCentralizerCompact`) gives compactness of
the stabilizer of a regular elliptic element modulo the centre, that is, of `T/Z`.

**Consumer.** The proof of `InnerFormEllipticGermIdentityStatement`, together with the ray
lemma and block (iii).

## What the Library's building directories supply

Checked in the Library at commit `74567eb5`:

- `Langlands/Geometry/Building` formalizes Kaletha–Prasad building data (`KPBuildingDatum`,
  `ParahoricBuildingData`) by axioms, with descent and fixed-point statements. The `GL_2` tree
  and lattice-class comparisons (`GeneralLinearTreeStatement`) are proved in
  `GeneralLinearTreeProof` (`generalLinearTwoTree`, `generalLinearTwoLatticeClass`). The five
  `GL_N` parahoric and depth-zero comparisons of `DepthZero/GeneralLinearStatement` are proved
  in the `DepthZero/GeneralLinear…Proof` modules. KP Corollary 4.2.14
  (`BoundedSubgroupFixedPointStatement`, for supplied data satisfying the axioms) is proved in
  `BoundedSubgroupFixedPointProof` (`boundedSubgroupFixedPoint`). The Moy–Prasad Lie lattices
  of the data are `moyPrasadLie` and `lieFiltrationOnBuilding`. No module treats `GL_m(D)` with
  `D ≠ F`, and none proves
  contractibility of a convex or fixed-point set. The route uses none of these modules: it
  works with the facet poset given by the hereditary orders themselves and builds no second
  building.
- `Langlands/BruhatTits` (integral models, Moy–Prasad filtrations, special compact subgroups)
  concerns the group and `GL_N`-type models. The route uses the orders `𝔄` directly as the
  lattices `𝔤_{σ,0}`.
- `Langlands/BushnellKutzko/LatticeChain` and its companions are the base of block (i), as
  described there.

## References

- J. D. Rogawski, *Representations of GL(n) and division algebras over a p-adic field*, Duke
  Math. J. 50 (1983), 161–196 (`rogawski-1983-gl-division`; file
  `Rogawski--Representations of GL(n) and division algebras over a p-adic field--1983.pdf`,
  SHA-256 `31934b0a029830de7e7fcad7c8b3a6d82c46aae751c437e8d21ef34aa528d166`): Theorem 2.2,
  Lemmas 3.1–3.3. Printed page numbers are the PDF page numbers plus 160.
- P. Schneider and U. Stuhler, *Representation theory and sheaves on the Bruhat–Tits building*,
  Publ. Math. IHÉS 85 (1997), 97–191 (`schneider-stuhler-1997-building`): §III.4.
- R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. (2) 127 (1988), 629–646
  (`kottwitz-1988-tamagawa-numbers`; printed page = PDF page + 627): Theorem 1 (p. 631), §2
  (pp. 634–635), Theorem 2 and Rogawski's corollary (p. 635).
- C. J. Bushnell and A. Fröhlich, *Non-abelian congruence Gauss sums and p-adic simple
  algebras*, Proc. London Math. Soc. (3) 50 (1985), 207–264
  (`bushnell-frohlich-1985-nonabelian-congruence-gauss-sums`): §1.2.
- F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), 259–301
  (`bruhat-tits-1984-schemas-groupes-classiques`): Theorem 2.11.
- C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
  (1993), §1.1, as followed by `Langlands.BushnellKutzko.LatticeChain`.
