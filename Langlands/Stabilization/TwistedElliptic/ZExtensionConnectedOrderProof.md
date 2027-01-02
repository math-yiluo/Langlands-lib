# Proof of the change of connected order under a z-extension

Let $K\to B\to H$ be a z-extension and $Q$ the torus quotient of $B$ by its simply connected derived subgroup. `zExtensionConnectedOrder` compares the two terms of the order separately.

The induced kernel gives a bijection on localization kernels by `inducedCentralLifting`, and `CocenterIntegration.card_sha` equates the sizes for $B$ and $Q$. The connected order of $B$ agrees with that of $Q$ by `CocenterIntegration.order_eq`. For $Q$ the numerator is $|H^1(F,C_Q)|$ by `TorusClassOrder.order`, where $C$ denotes geometric adelic classes.

On the other hand `centralAmbientPair` computes the numerator for $H$ using $[C_K\to C_Q]$ in degrees $-2,-1$. The class cocycle primitive given by `inducedTorusVanishing` makes $H^1(F,C_K)$ trivial. Its inverse supplies the boundary in the convention for `CoeffComplex`. Thus `CoeffComplex.pair_card` gives the numerator for $H$ as
$$
|H^1(F,C_Q)|\cdot |\ker(H^2(F,C_K)\to H^2(F,C_Q))|.
$$
The restriction index for $K\to Q$ equals that for $K\to B$ by character descent, and it is positive by `centralRationalIndices`. Hence `torusClassTwoKernel` identifies the second factor with this common index. Combining the numerator and denominator comparisons gives the claimed formula.
