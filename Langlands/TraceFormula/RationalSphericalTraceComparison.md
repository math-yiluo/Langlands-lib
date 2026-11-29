# The rational spherical comparison with two split auxiliary places

The module `Langlands.TraceFormula.RationalSphericalTraceComparison`
defines the proposition
`RationalSphericalConcordanceAtAuxiliaryPairStatement.{u, v}` and proves
that it implies `RationalSphericalConcordanceNearEllipticStatement.{u, v}`
(theorem `rationalSphericalConcordanceNearElliptic_of_auxiliaryPairs`). It
does not prove the proposition itself.

## The proposition

`RationalSphericalConcordanceAtAuxiliaryPairStatement` is a comparison of
orbital integrals at one rational norm pair. Its data are:

**Local data.** A prime `p`, `p`-adic fields `F`, `E` (`PadicField p`) with
`E` an `F`-algebra compatible with the `ℚ_p`-structures, an `F`-algebra
automorphism `σ` of `E` with `IsCyclicAlgebra σ (m + 1)`, equal
ramification indices of `E` and `F` (the extension is unramified), a rank
`r`, an algebra homomorphism `b` from the spherical Hecke algebra of
`GL_{r+1}(E)` to that of `GL_{r+1}(F)` with
`IsUnramifiedBaseChangeHom F E (m + 1) r b`, and a spherical function `φ`
on `GL_{r+1}(E)`.

**Global data.** Number fields `K`, `L` (in `Type`) with `L` a
finite-dimensional `K`-algebra, and a `K`-algebra automorphism `σK` of `L`
with `IsCyclicAlgebra σK (m + 1)`, such that

* every infinite place of `K` splits in `L` with `σK` acting as the cyclic
  shift (`IsCyclicShiftSplit`);
* outside every finite set of finite places and above every bound on the
  norm there is a finite place of `K` whose prime ideal remains prime in
  `L`.

**Places.** Three distinct finite places `v₀`, `vCusp`, `vEll` of `K`, with
`vCusp` and `vEll` split in `L` with `σK` acting as the cyclic shift, and
ring isomorphisms `eF : K_{v₀} ≃ F`, `eE : K_{v₀} ⊗_K L ≃ E`, continuous in
both directions, such that `eE` restricts to `eF` and carries
`id ⊗ σK` to `σ`.

**Cuspidal pair at `vCusp`.** Haar measures `ρF` on
`Gc = GL_{r+1}(K_{vCusp})` and `ρE` on `GL_{r+1}(K_{vCusp}^(m+1))`, and
Schwartz–Bruhat functions `ψ_0, …, ψ_m` on `Gc`, with
`cuspF = convolutionProduct ρF ψ` and `cuspE` the split tensor of the
`ψ_j`, such that

* `cuspE` and `cuspF` are concordant for the cyclic shift
  `splitCyclicShift`, the degree `m + 1` and the measures `ρF`, `ρE`;
* `ψ_0` and `cuspF` have vanishing constant terms
  (`HasVanishingConstantTerms`).

**Rational pair.** `δ ∈ GL_{r+1}(L)` and `γ ∈ GL_{r+1}(K)`, norm associated
for `σK` and `m + 1`, with `γ` regular semisimple and such that

* the images of `γ` in `GL_{r+1}(K_{v₀})`, `GL_{r+1}(K_{vCusp})` and
  `GL_{r+1}(K_{vEll})` are regular elliptic;
* `cuspF` equals one at the image of `γ` at `vCusp`;
* for every Haar measure on `Gc`, every right-invariant Haar measure on the
  centralizer of the image of `γ` and every compatible quotient measure,
  the orbital integral of `cuspF` at the image of `γ` is nonzero.

**Conclusion.** `ConcordAt σ (m + 1) (sphericalHaar F r) (sphericalHaar E r)
φ (b φ)` holds at the images of `δ` and `γ` under the coefficient
isomorphisms: the orbital integral of `b φ` at the image of `γ` and the
twisted orbital integral of `φ` at the image of `δ` agree for all
associated measures, in the sense of `Langlands.BaseChange.ConcordAt`.

The cuspidal pair is quantified before the rational pair, so one pair of
test functions at `vCusp` serves all rational pairs considered.

## The reduction

`RationalSphericalConcordanceNearEllipticStatement` has the same local and
global data, with a degree `l` such that `IsCyclicAlgebra σ l` (so `l` is
positive and is written `m + 1`), and with in addition arbitrarily large split finite places
outside every finite set, the place `v₀` with its coefficient
isomorphisms, and a norm-associated pair `(δ₀, γ₀)` at `v₀` with `γ₀`
regular elliptic. It asks for a finite set of places containing `v₀`,
regular norm-associated pairs and neighborhoods of them at those places,
with the given pair at `v₀`, such that the conclusion above holds for every
rational norm-associated pair `(δ, γ)` with `γ` regular semisimple whose
local images lie in all the neighborhoods.

`rationalSphericalConcordanceNearElliptic_of_auxiliaryPairs` derives it
from the proposition as follows.

1. The availability of split places gives a split place `vCusp ≠ v₀` and
   then a split place `vEll` distinct from both.
2. `splitCuspidalCalibration`, for the completion at `vCusp` (a
   characteristic-zero nonarchimedean local field) and the Haar measure
   `ρF = Measure.haar`, gives `ρE`, the functions `ψ_j`, concordance,
   vanishing of the constant terms, and a nonempty open set `V₁` of regular
   elliptic points at which `cuspF` equals one and has nonzero orbital
   integrals for all measures compatible with `ρF`.
3. `rationalAuxiliaryNeighborhoods` gives the finite set `{v₀, vCusp, vEll}`
   with norm-associated regular elliptic pairs and neighborhoods: the given
   pair at `v₀` with a neighborhood of `γ₀` consisting of regular elliptic
   elements, the set `V₁` at `vCusp`, and a neighborhood consisting of
   regular elliptic elements at `vEll`.
4. For a rational pair meeting the neighborhoods, the three ellipticity
   conditions and the value and nonvanishing conditions at `vCusp` hold,
   and the proposition applies. The proposition asks for nonvanishing with
   respect to every ambient Haar measure on `Gc`; the private lemma
   `cuspOrbitalNonvanishing_anyHaar` deduces this from the case of `ρF`,
   since two Haar measures differ by a positive scalar and scaling the
   quotient measure by it preserves compatibility and multiplies the
   orbital integral by the scalar.

## Sources

This is the choice of auxiliary places in the global proof of the
fundamental lemma: a place with a cuspidal test function, which makes the
simple trace formula available, and a place where the test function is
supported on regular elliptic elements. See Arthur–Clozel (1989), Ch. 1,
proof of Theorem 4.5, and Henniart–Lemaire (2011), I.6.6–I.6.8. In those
sources the auxiliary functions are chosen at places where the extension
is split; the formulation as a proposition about one rational pair is
internal to this Library.
