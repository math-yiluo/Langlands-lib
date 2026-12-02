# Support of the unit of the spherical Hecke algebra as a finite local test

Module `Langlands.TraceFormula.SphericalUnitSupport` proves
`mem_localIntegral_of_finiteSphericalTest_one_ne_zero`: for a finite place `v`
of a number field `K` and `r : ℕ`, if the finite local test
`finiteSphericalTest v r 1` given by the unit of the spherical Hecke algebra of
`GL_{r+1}(K_v)` is nonzero at `g`, then `g` lies in the integral subgroup
`FiniteAdelicGL.localIntegral K (r + 1) v` (`GL_{r+1}(O_v)`).

## Proof

The unit of the spherical Hecke algebra is the standard element of index zero
(`standardHeckeElement_zero`), the indicator of the double coset of the
identity, which is the spherical subgroup (`standardHeckeElement_apply`,
`standardDiagonal_zero`, `Hecke.TestFunction.doubleCosetSet_one`); the spherical
subgroup is the integral subgroup (`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`).
This is the computation in the proof of `unramifiedUnitConcordanceLevel`
(module `Langlands.TraceFormula.UnramifiedUnitConcordanceLevel`), stated as a
lemma about the support.
