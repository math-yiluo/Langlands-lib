# Tempered twisted traces detect σ-elliptic orbital integrals

This module proves the σ-elliptic case of Arthur–Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula* (1989), Chapter 1, Proposition 2.7 (printed
pp. 15–17), for nonarchimedean local fields of characteristic zero. The global argument is in
[CyclicEllipticDetection](CyclicEllipticDetection.md). This module supplies the
globalization of the local extension and the local field structure on `E`.

## Statement

`Langlands.TraceFormula.sigmaEllipticOrbitalIntegral_eq_zero_of_tempered` has the following
hypotheses.

- The adelic localization statement `GeneralLinearWeilAdelicLocalizationStatement.{0}`.
- A nonarchimedean local field `F` of characteristic zero in universe `uF`.
- A topological ring `E` in universe `uE` that is a field and an `F`-algebra with the
  module topology.
- A generator `σ` of `E/F` with `IsCyclicAlgebra σ l`, and a natural number `r`.

The `GL_{r+1}(E)` topology, Borel structure and Haar measure `μ` are fixed as in
`TwistedTemperedOrbitalDensityStatement`. Let `φ` be a Schwartz–Bruhat function on
`GL_{r+1}(E)`. Suppose that `twistedDistribution μ π hπ A φ = 0` for every irreducible
admissible tempered representation `π` on a complex vector space in universe `uW` and every
`SigmaIntertwiner σ (r + 1) π` `A`. Then `sigmaOrbitalIntegral σ (r + 1) δ νδ φ = 0` for
every σ-elliptic `δ` (`IsSigmaElliptic σ l δ`). This holds for every right-invariant Haar
measure `μδ` on the σ-centralizer and every quotient measure `νδ` compatible with `μ` and
`μδ` in the sense of `IsCompatible`.

The hypotheses and conclusion are those of `TwistedTemperedOrbitalDensityStatement` with
σ-regularity replaced by σ-ellipticity. The localization statement remains an explicit
hypothesis in this module.

## Lean proof

The proof argues by contradiction from a nonzero orbital integral.

1. `IsCyclicAlgebra.pos` writes `l = m + 1`.
2. `cyclicFieldGlobalization` (the proof of `CyclicFieldGlobalizationStatement`) gives
   number fields `K` and `L`, a generator `σK` of `L/K` of degree `m + 1` and a finite place
   `v₀` of `K`. At `v₀` it gives a bicontinuous ring isomorphism from the completed tensor
   algebra `K_{v₀} ⊗[K] L` onto `E` carrying `id ⊗ σK` to `σ`. It also gives finite split
   places outside any prescribed finite set.
3. The split-place clause, applied to `{v₀}` and then to `{v₀, p₁}`, gives two further finite
   places `p₁` and `p₂`. Each carries a `K_p`-algebra isomorphism of its completed tensor
   algebra with `K_p^{m+1}` that sends `id ⊗ σK` to the cyclic shift. The three places are
   pairwise distinct because each new place avoids the earlier ones.
4. `LocalField.FiniteExtension.valuativeRel` and
   `LocalField.FiniteExtension.isLocalField_of_isModuleTopology` make `E` a nonarchimedean
   local field. The injective algebra map from `F` gives characteristic zero.
5. The tensor algebra `K_{v₀} ⊗[K] L` with the module topology is the local base change
   algebra `LocalBaseChangeAlgebra K L (.inr v₀)`, and `id ⊗ σK` is its local Galois action
   `localGalois`. The isomorphism from step 2 therefore has the form required by
   `cyclicEllipticDetection_false`, and so do the split isomorphisms from step 3. That
   theorem with the nonzero orbital integral gives `False`.

## Relation to the literature

Arthur–Clozel prove Proposition 2.7 by globalizing the local extension and comparing the
simple twisted trace formula for a global test with a single elliptic geometric term. They
then pass from elliptic to general σ-regular elements by descent to Levi subgroups. This
module covers only the σ-elliptic elements. The globalization is the number-field version
of Arthur–Clozel, Chapter 1, §6.3 (printed pp. 54–55), as formalized in
`CyclicFieldGlobalizationStatement`.
