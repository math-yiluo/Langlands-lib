# Adjoint Euler blocks over a number field

The partial ratios in James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8), use the adjoint action on weight spaces. `Langlands.TraceFormula.Ordinary.OutsideAdjoint` connects the one-dimensional normalizing factors to the matrix realization of those spaces in `Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphic`. In the untwisted case the twist is trivial. The calculations also apply to the fixed centre in the twisted setting.

## The local polynomial

For an adjoint test `A` and a Frobenius family `x`, `Adjoint.block` uses the absolute ideal norm of the finite place and the intrinsic `eulerPolynomial` of the restriction of conjugation by the Frobenius matrix to `A.space`. The input scale converts a real root coordinate to the imaginary shift. `EulerBlock.factor_cpow` identifies the exponential convention with evaluation at \(q^{-s-ikt}\).

`Adjoint.stable` proves the restriction is defined. Conjugating a curve in the ambient dual group through the identity gives a curve whose tangent is the conjugate tangent, since the matrix coordinate of the L-group normalizes that group. Each element of the fixed centre commutes with the matrix coordinate, so the transformed tangent remains in the same weight space. This is the conjugation argument used for the weight decomposition in `AdjointWeightProof`, specialized here to the fixed centre. On that space the dual group gives linear changes of basis with inverses supplied by the inverse group elements. `Adjoint.polynomial_congr` uses invariance of the Euler polynomial under this equivalence. Consequently `Adjoint.block_congr` gives equality at every included place for conjugate families, even when the changes of basis vary with the place.

## The product

`hasPartialL_iff` identifies `HasPartialL` with global meromorphicity and `HasEulerProduct` on the full index type. A single right half-plane is equivalent to all sufficiently far right half-planes, and a vanishing denominator would give a zero factor in the totalized reciprocal and hence a zero product. `Adjoint.hasL_iff` applies this equivalence to the outside places of a number field. The nonzero germ required by `PartialL` follows from convergence to a nonzero value there. This is a comparison of continuation conditions and supplies neither the initial continuation of automorphic products nor a growth estimate.
