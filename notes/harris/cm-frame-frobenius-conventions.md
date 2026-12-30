# Frobenius places and right-frame tests on the Harris CM tower

## Which formula to use

For the normalized Harris–Taylor tower, let \(i_0\) be the distinguished complex embedding of the CM field \(F\) and let \(v_\theta\) be the place determined by \(\theta i_0\). Put \(\theta^c=\theta\circ\mathrm{conj}\). The trace of geometric Frobenius at **\(v_\theta\) on the original tower** calls for the spherical test and the right-frame polynomial indexed by **\(\theta^c\)**. The label of the automorphic output place will be different from the label on the tower.

The [regular-support Lefschetz theorem](../../Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzRegularLefschetz.md) implements this comparison. Its hypothesis of regular support at an auxiliary place matters. For the Galois construction use [the route through isolation and purity](theorem-12-purity-route.md). For a trace comparison without weights, first check the support, level and isolation hypotheses of the proposed replacement. The unrestricted trace identity does not follow just by erasing the regular-support condition.

## Two distinct changes of convention

1. **Action on frames.** Ordinary Hecke actions are related to the right frames by \(g\mapsto\operatorname{op}(g^{-1})\). With the notation of the [frame polynomial](../../Langlands/Shimura/Unitary/KottwitzFramePolynomial.md), the change of operator sends the eigenvalue \(\beta\) to \(p^{fd}/\beta\). Use `IsKottwitzFramePolynomial` for the transported action. Changing the polynomial alone does not transport the base field.
2. **CM base.** The [normalized scalar map](../../Langlands/Shimura/PEL/HarrisHodgeTraceNormalization.md) is the reflex scalar map followed by CM conjugation. Pullback by the conjugation of the base cancels this extra involution in the [generic-fibre comparison](../../Langlands/Shimura/PEL/HarrisKottwitzGenericFibre.md). In Lean, `countReflexEmbedding θ` is `θ.comp (starRingEnd ℂ)`. The finite-place comparison is `harrisPlace_conjugatedBase`. Use the same index for the count, its base change and the Satake evaluation. Keep the coefficient embedding and the choice of geometric Frobenius separate from this index.

For an output place \(w=v_\eta\) take \(\theta=\eta^c\). The automorphic matching is at \(\eta\). If \(H\) denotes the original isolated cohomology, the Euler polynomial of \(c_F^*H\) at \(w\) is that of \(H\) at \(\bar w=v_\theta\). The count uses \(\theta^c=\eta\). This is the role of `hasEulerPolynomialAt_pullback_cmConjugation` in the [Galois comparison](../../Langlands/Shimura/PEL/RightFrame/HarrisCohomologicalTransferGaloisReductionProof.md). Do not conjugate the output index a second time. In particular the local matching in `RightFrame.IsClozelSimilitudeTransfer` compares spectral parameters at the requested place.

## A split rank-three check

Keep the two physical factors in the order \(w,\bar w\). For Hodge multiplicities \((2,1)\) at \(j=1\), the untransported and transported cosets have determinant valuations \((2,1)\) and \((1,2)\) respectively. A class character with values \(\zeta,\zeta^{-1}\) on these factors, where \(\zeta\) has order three, gives the two scalars \(\zeta\) and \(\zeta^{-1}\). In an isolated summand with the indicated twists, a nonzero multiple of \(\zeta^{-j}(1+p^j+p^{2j})\) cannot equal a fixed integer multiple of \(\zeta^j(1+p^j+p^{2j})\) for two consecutive positive powers. Divide the two equalities to see this. This tests the convention under the stated hypotheses. A global counterexample would also require realizing the datum, character and isolation. Balanced multiplicities can conceal the distinction.

See [the comparison of the two tests](kottwitz-count-target-test-comparison.md) for the double cosets, local degrees, transport of the triple, Haar measures and orbital integrals.

## Reading the earlier interfaces

In `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel` and its `RightFrame` namespace the following chart clauses are historical. The first column lists suffixes of `CMHarrisKottwitz`.

| Suffixes | Scope of the warning |
| --- | --- |
| `FixedVectorPowerTraceStatement`, `PowerTraceIdentityStatement`, `TraceIdentityStatement` | Both versions need a fresh chart comparison before use on this tower. |
| `PowerTraceInputs`, `TraceComparisonStatement`, `LambdaAdicStatement`, `RegularMiddleDegreeStatement` | Passing to virtual polynomials, weights or middle degree retains the index issue. |
| `HeckeTraceStatement`, `HeckeTraceOnStatement` | The right-frame Hecke projection retains the index. Check the chosen chart family, especially its unrestricted specialization. |
| `HeckeFrobeniusTraceStatement`, `MatchedHeckeFrobeniusTraceStatement`, `LefschetzGeometricSideStatement` | In these right-frame formulations the issue already occurs in the test datum. |

The parent namespace also requires the change of frame. The conditional `HarrisKottwitzMiddleDegreeStatement` in either namespace assumes the corresponding earlier lambda-adic statement and repeats the old chart in its conclusion. An implication can remain valid without a proof of its premise. In particular, keep the hypotheses of the earlier middle-degree Galois reduction visible. An unrestricted formula requires its own proof. Use a separate, explicitly transported statement when proving such a result.

The independent fixed-vector lemmas, degree bounds, good reduction, vanishing, local admissibility, spectral isolation and polynomial descent are available with their own hypotheses. A local polynomial predicate by itself makes no assertion about a Frobenius action on cohomology.

## References

- R. Kottwitz, [On the λ-adic representations associated to some simple Shimura varieties](https://doi.org/10.1007/BF02100620), §§1 and 5, pp. 654–657 and 661–663. Compare the place on both sides of (5.5).
- R. Kottwitz, [Points on some Shimura varieties over finite fields](https://doi.org/10.1090/S0894-0347-1992-1124982-1), §§5, 16 and 19, especially pp. 389–390, 430–434 and 442. The correction concerning the inverse Shimura homomorphism is distinct from the CM change of base above.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1–2, especially Lemma III.1.2 on p. 90 and the level action on pp. 91 and 94–96.
