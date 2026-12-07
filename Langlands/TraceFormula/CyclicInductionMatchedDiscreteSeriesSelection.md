# Discrete-series selection with matched archimedean kernels

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)* (1995), §8.7, printed p. 175, select a cuspidal representation `T` of
`GL_{r+1}` over `L` whose component at a distinguished place is a given
discrete series. They use a global test with nonzero trace. The comparison of
§§8.8–8.10 then pairs this test with a test on `GL_{(r+1)d}` over `K`, so its
archimedean factor must be matched place by place with an archimedean test on
the induced group.

`CyclicInductionMatchedDiscreteSeriesSelectionStatement` is an implication.
Its premise is the local selection-test statement
`GeneralLinearDiscreteSeriesSelectionTestStatement`. At every finite completion
of a number field, it gives each irreducible admissible square-integrable
representation `ρ` of `GL_{r+1}` a test `φ` with two properties. First, every
irreducible admissible unitarizable generic representation whose character does
not vanish at `φ` is a unitary unramified determinant twist of `ρ`. Second, the
orbital integrals of `φ` are nonzero on a nonempty open set.
Under that premise the statement takes the data of
`CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement`. These are a cyclic
extension `L/K` of number fields of degree `d` with generator `σ` and compact
quotient `𝔸_L/L` (`CompactSpace (AdeleQuotient L)`), a basis `b` of `L` over `K`, a
unitary Hecke character `χ` of `K` with norm kernel `L`, a nonzero `e₀ ∈ L` with
`σ e₀ = (-1)^((r+1)(d-1)) e₀`, and the supply of finite places of `K` with prime
extension to `L`. They also include a finite set `B`, a place `w₀` above `p₀`, a
local field `E` with a bicontinuous isomorphism `θ` onto the completion at `w₀`, an
irreducible square-integrable representation `τ` of `GL_{r+1}(E)`, and Haar
measures at the finite places. It further assumes that `L/K` splits with the
cyclic shift at every infinite place of `K`, that `χ` has trivial infinity
component, and that the determinant weights `ϖ_v` at the infinite places are
trivial. It also takes Haar measures at the infinite places. The conclusion of
`CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement` holds: two inert
unramified auxiliary places with matching factors, a global test `a ⊗ f` with
nonzero cuspidal trace, and a cusp `T` with unitary central character whose
local characters are nonzero on the prescribed finite factors and whose component
at `w₀` is an unramified unitary twist of `τ`. In addition, for every infinite
place `v` of `K` there are compactly supported continuous tests `φ_v` on
`GL_{(r+1)d}(K_v)` and `f_v` on `GL_{r+1}(K_v ⊗_K L)`. They are
weighted-transfer matching for the normalized local factor
`cyclicInductionPlaceFactor` and the given Haar measures. The archimedean kernel
`a` satisfies `a(g) = ∏_v f_v(g_v)`, where `g_v` is the component above `v`
(`infiniteLocalGL`). A smooth compactly supported kernel `Φ` on `GL_{(r+1)d}(K_∞)`
satisfies `Φ(g) = ∏_v φ_v(g_v)` (`infiniteUpperGL`) and takes nonnegative real
values.

The statement asserts matching of the factors place by place only. It asserts
no global identity of orbital integrals or traces for the products.

## Proof

`cyclicInductionMatchedDiscreteSeriesSelection` applies
`cyclicInductionAuxiliaryKernelDiscreteSeriesSelection` to the class of
kernels `a` for which such `φ_v`, `f_v` and `Φ` exist. Its positivity
hypothesis is `cyclicInductionInfinitePositiveKernelsStatement` with `m = r + 1`.
For every point `g₀` of `GL_{r+1}(L_∞)`, that statement gives matched tests whose
lower product `κ` is a smooth compactly supported kernel with nonnegative real
values and positive real part at `g₀`. Its upper product `Φ` is a smooth
compactly supported kernel with nonnegative real values.
`ArchimedeanGL.kernelToContinuousMap_apply` identifies the values of
`kernelToContinuousMap` with those of the kernel.
