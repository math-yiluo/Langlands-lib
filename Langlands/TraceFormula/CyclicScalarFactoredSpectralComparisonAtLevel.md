# The scalar cuspidal spectral comparisons at a prescribed finite level

Module `Langlands.TraceFormula.CyclicScalarFactoredSpectralComparisonAtLevel`
states and proves the comparison of the ordinary and twisted scalar cuspidal
expansions of `Langlands.TraceFormula.CyclicScalarCuspidalSpectralComparison`
and its factored form from `Langlands.TraceFormula.CyclicScalarFactoredSpectra`
at a finite level `s` given in advance. The Library comparisons
`CyclicScalarCuspidalSpectralComparisonStatement` and
`CyclicScalarFactoredSpectralComparisonStatement` assert the identities at every
level containing some level `s ⊇ s₀` that they do not name. Here `s` is given
and `L/K` is assumed unramified at every finite place outside `s`; then the
identities hold at every finite level `t ⊇ s`. In particular, a finite place
outside `s` at which the extension is unramified can be kept outside the level
of the test functions.

## Setting

`K` and `L` are number fields with `L` a finite-dimensional `K`-algebra,
`r : ℕ` and `n = r + 1`, `σ : L ≃ₐ[K] L`, `mF a` and `mL w` are measures on
`GL_n` of the completions at the infinite places of `K` and `L`,
`D : CyclicScalarCuspidalSpectra K L r σ` fixes the ordinary and twisted
cuspidal summands on the scalar quotients and the permutation of the twisted
ones by the twist, `C : CyclicScalarFactoredSpectra K L r σ mF mL D` fixes
restricted local factors of these summands, `s` is a finite set of finite places
of `K`, `l : ℕ` and `A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL` is
a matched pair of archimedean tests. `CyclicMatchedFiniteTests K L r σ l H t`
are the matched finite tests at the places of a finite set `t` for the local
Haar data `H`.

## Statements

Both statements assume the global matching of orbital integrals
(`GeneralLinearBaseChangeGlobalMatchingStatement`), the comparison of the
traces at the base place (`GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`),
`IsCyclicAlgebra σ l`, that all `mF a` and `mL w` are Haar measures, and that
for every finite place `p ∉ s` every place `q` of `L` above `p` has
ramification index one.

`CyclicScalarCuspidalSpectralComparisonAtLevelStatement K L r σ mF mL D s l A`
then gives local Haar data `H` whose finite components are
`finiteIntegralHaar K n p` and `finiteWeilProductHaar K L n p` and whose
infinite components are `mF a` and `A.mWeil a`, and a real `c > 0`, such that
for every finite level `t ⊇ s` and every `P : CyclicMatchedFiniteTests K L r σ l H t`,
with `f` and `φ` the adelic test functions on the base group and on the Weil
restriction built from `A` and `P`, both are integrable and:

* the compression of the integrated operator of `f` to every ordinary summand,
  and of the twisted operator `R(φ) ∘ J` to every twisted summand, is trace
  class;
* the traces of the compressions to the ordinary summands sum to the trace of
  the integrated operator `R(f)` on the `L²` space of the scalar quotient;
* the traces of the compressions to the twisted summands fixed by the
  permutation `D.perm` sum to the trace of `R(φ) ∘ J`;
* `trace (R(φ) ∘ J) = c · trace R(f)`.

`CyclicScalarFactoredSpectralComparisonAtLevelStatement K L r σ mF mL D C s l A`
gives compactness of the local integral subgroups `UF p` and `UE p`,
integrability of the archimedean tests `bF ∘ dF` and `bE ∘ dE` of `A`, local
Haar data `H` as above and a real `c > 0` such that for every `t ⊇ s` and every
matched finite tests `P` at `t`, the ordinary weights

`(C.lower Q).scale · trace B_Q · ∏_{p ∈ t ∪ exceptional} Θ_{Q,p}(f_p)`

over the ordinary summands `Q` and the twisted weights

`(C.twist Q).scale · trace (B_Q ∘ A_∞) · ∏_{p ∈ t ∪ exceptional} Θ^σ_{Q,p}(φ_p)`

over the fixed twisted summands `Q` have sums `X` and `Y` with `Y = c · X`.
Here `B_Q` is the integrated operator of the archimedean test on the infinite
factor of `C.lower Q` (respectively `C.upper Q`), `A_∞ = (C.twist Q).AInf`,
`Θ_{Q,p}` is the character distribution (`Character.distribution`) of the local
factor `(C.lower Q).ρ p` for the measure `μF p`, `Θ^σ_{Q,p}` is the twisted
distribution (`twistedDistribution`) of `(C.upper Q).ρ p` with the intertwiner
`(C.twist Q).A p`, the exceptional places are those of the factor, and the
finite tests of `P` are padded by the indicators of the integral subgroups at
the exceptional places outside `t` (`padRestrictedFiniteTests`). These are the expressions of
`CyclicScalarFactoredSpectralComparisonStatement`, verbatim.

## Proofs

`cyclicScalarCuspidalSpectralComparisonAtLevel` follows the proofs of
`cyclicScalarMatchedConvolutionTrace` and `cyclicScalarCuspidalSpectralComparison`.
The local Haar data come from `cyclicTraceLocalHaar` and are normalized on the
integral subgroups (`finiteIntegralHaar_self`, `finiteWeilProductHaar_self`).
`unitConcordanceOutsideLevel_of_unramified` (module
`Langlands.TraceFormula.UnramifiedUnitConcordanceAtLevel`) gives
`UnitConcordanceOutsideLevel K L r s σ l` from the unramifiedness outside `s`.
With it, `uniformMatchedConvolutionAcrossLevels`, applied with the scalar tori
and the twist data `D.hΘ`, `D.hΘμ`, gives one `c > 0` and, for every `t ⊇ s`
and `P`, integrability, trace class, cuspidal range and the trace identity.
`groupSchemeTwistedCuspidalSpectralExpansion` expands both traces over the
summands of `D`.

`cyclicScalarFactoredSpectralComparisonAtLevel` is the proof of
`cyclicScalarFactoredSpectralComparison` applied to
`cyclicScalarCuspidalSpectralComparisonAtLevel`: the archimedean operators are
trace class by `schemeArchimedeanTraceTransport`, the padded restricted tests
agree with the adelic tests (`restrictedSpectralTest_pad`,
`baseRestrictedSpectralTest`, `cyclicRestrictedSpectralTest`), and the
`trace_eq` fields of the restricted factors of `C` identify each summand's
trace with its weight.

## Origin

In Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(printed pp. 54–55), the comparison of the trace formula with its twisted form
leading to (6.2) uses test functions that are unramified at the finite places
outside a finite set of places; this set contains the places where the cyclic
extension ramifies (as in the set `S` of Theorem III.3.1 quoted there), and the
separation by Hecke eigenvalues uses the places outside it. The statements here
are the Library's comparisons with this finite set as a parameter: they are
derived from `CyclicScalarCuspidalSpectralComparisonStatement` and
`CyclicScalarFactoredSpectralComparisonStatement`, whose proofs enlarge a given
level by the ramified places (`unramifiedUnitConcordanceLevel`) and do not name
the result. `ramifiedFinitePlaces K L` and
`ramificationIdx_eq_one_of_notMem_union_ramified` show that `s₀ ∪ ramifiedFinitePlaces K L`
satisfies the hypothesis for every finite `s₀`.
