# The trace comparison with a cuspidal factor at a division place, with its constant fixed by volumes

The module `Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`
defines the proposition `DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`. It does
not prove it.

The proposition combines two statements of the Library about the trace comparison between
`G = GL_n` and the unit group `G' = Aˣ` of a central division algebra `A` of dimension `n²` over a
number field `E`, division at two distinct finite places `p₁`, `p₂` and split at every other
place:

- from `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`, the test functions and the
  conclusions: the factor on `G` at the division place `p₁` has vanishing constant terms and
  matches the factor on `G'` there, the factors at `p₂` match with regular elliptic support on
  `G` and regular support on `G'`, both operators are trace class, `tr R'(f') = c · tr R(f)`,
  and the range of `R(f)` lies in the cuspidal subspace;
- from `DivisionAlgebraCuspidalProductTraceComparisonStatement`, the integral levels of `G'`
  equal to the chart preimages of `GL_n(O_p)` at every finite place `p ≠ p₁, p₂`, and the volume
  identity that fixes the constant `c`.

## Setting

`E : Type` is a number field and `A : Type` carries `[Ring A] [Algebra E A]
[FiniteDimensional E A] [Algebra.IsCentral E A]` with `Module.finrank E A = n ^ 2`. The
proposition also takes the Library inputs used to state its conclusions:
`hPD : ParabolicDynamicStatement.{0}`, which enters the definition of the cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule`, and the connected-reductivity witnesses
`hD : IsConnectedReductive Gₐ` and `hG : IsConnectedReductive GLₙ`, which define the canonical
right actions of the adelic groups on `L²` of the quotients `A_G G(E) \ G(𝔸_E)` by the positive
split centres (`canonicalIntegratedAction`). The local data are as in the two statements above:
for `j = 1, 2`, a central division algebra `Δ_j` over `E_{p_j}` with its module topology, an
algebra isomorphism `t_j : E_{p_j} ⊗[E] A ≃ Δ_j`, and Haar measures `μ_j` on `GL_n(E_{p_j})` and
`μ'_j` on `Δ_jˣ`. The hypotheses are that `E_p ⊗[E] A ≅ M_n(E_p)` at every finite place
`p ≠ p₁, p₂` and `E_∞ ⊗[E] A ≅ M_n(E_∞)`. That `A` is a division algebra follows from the chart
`t₁` (`divisionRing_of_divisionChart`).

## Statement

There are algebra isomorphisms `s p : E_p ⊗[E] A ≃ M_n(E_p)` at the finite places `p ≠ p₁, p₂`
and `sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`, subgroups `U' i` of the local points of `G'`, and a real number
`c`, such that:

1. `0 < c`;
2. `U'` is uniformly integral, every adelic point of `G'` has its component in `U' p` at almost
   every finite place `p`, and `U' p` is compact and open at every finite place;
3. at every finite place `p ≠ p₁, p₂`, `U' p` is the preimage of `GL_n(O_p)` under `s p` (read
   through `finiteAlgebraPlaceUnitEquiv`);
4. (*the constant*) for every Haar measure `μinf` on `G(E_∞)` and measurable sets `W ⊆ G(E_∞)`,
   `V_j ⊆ GL_n(E_{p_j})`, `V'_j ⊆ Δ_jˣ` of finite positive measure,
   `c · vol(B) · μ'₁(V'₁) · μ'₂(V'₂) = vol(B') · μ₁(V₁) · μ₂(V₂)`, where `vol` is
   `Measure.haar` on the adelic groups, `B` is the set of points of `G(𝔸_E)` with component in `W`
   at infinity, in `V_j` at `p_j` (through `localGLEquiv`) and in `GL_n(O_p)` at every other
   finite place, and `B'` the set of points of `G'(𝔸_E)` with component in `W` at infinity
   (through `sInf`), in `V'_j` at `p_j` (through `t_j`) and in `U' p` at every other finite
   place;
5. (*the comparison*) for every finite set `S` of finite places containing `p₁` and `p₂`, every
   smooth compactly supported `fInf` on `GL_n(E_∞)`, locally constant compactly supported
   `floc p` on `GL_n(E_p)` and `f'_j` on `Δ_jˣ` with
   - `HasVanishingConstantTerms (floc p₁)` and `AreMatching μ₁ μ'₁ (floc p₁) f'₁`,
   - `IsEllipticSupported (floc p₂)`, `IsDivisionRegularSupported (f'₂)` and
     `AreMatching μ₂ μ'₂ (floc p₂) f'₂`,

   and for the restricted products `f` on `G(𝔸_E)` and `f'` on `G'(𝔸_E)` formed from these
   factors (through `t_j` at `p_j`, through `s p` at the other places of `S`, and through `sInf`
   at infinity) with the indicator functions of `GL_n(O_p)` and `U' p` outside `S`
   (`IsAdelicInfiniteFactorization`): `f` and `f'` are adelic tests, they are integrable, the
   canonical integrated actions `R(f)` and `R'(f')` are trace class,
   `tr R'(f') = c · tr R(f)`, and `R(f)` takes values in
   `canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG`.

## Why the constant is fixed

Clause 4 determines `c`: the sets `B`, `B'` and the local sets have finite positive measure.
Combined with the box-volume identity of `GroupSchemeL2ExactRestrictedTraceFactorizationStatement`
for both groups, it identifies `c` with the ratio `cD / cG` of the constants by which
`Measure.haar` on `G'(𝔸_E)` and on `G(𝔸_E)` exceed the restricted products of associated local
Haar measures. The trace identity then becomes an identity of sums of products of local traces
with no constant, which counts the summands of the two spectral decompositions with their
multiplicities.

## Sources

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*,
  Hermann, 1984, §B.1.a–b, printed p. 78 (source `bdkv-1984-representations-local-field`,
  printed page = PDF page − 4): with compatible measures on `G(𝔸)`, `G'(𝔸)` and the identified
  centralizers, the simple trace formulas give `trace ρ(φ) = trace ρ'(φ')`, read with the
  multiplicities of the summands in B.1.b.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  1989, Chapter 1, §4, (4.4)–(4.6), printed pp. 43–44 (source `arthur-clozel-1989-base-change`,
  PDF pp. 57–58): global orbital integrals of product functions as products of local orbital
  integrals for product measures.
- Getz–Hahn, *An Introduction to Automorphic Representations*, 2024, Lemma 17.8.3, printed
  p. 464 (source `getz-hahn-2024-automorphic-representations`): the factorization of a global
  orbital integral of a restricted product with the indicator functions of the integral
  subgroups at almost every place.
