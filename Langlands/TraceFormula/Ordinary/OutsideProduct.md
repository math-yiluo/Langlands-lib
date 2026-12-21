# Euler products and uniqueness after changing the omitted places

The partial functions preceding (3.7) in James Arthur, *A stable trace formula I. General expansions*, §3, p. 42, enter the outside coefficients via their values at imaginary twists. `Langlands.TraceFormula.Ordinary.OutsideProduct` explains how an Euler product determines those coefficients on regular parameters and how finite deletion affects the splitting on pp. 43–44.

For a set $A$ of places **included** in the product and a local determinant denominator $D_v(z)$, `HasEulerProduct A B f` requires a real $\sigma$ such that for all $\Re z>\sigma$,

$$\prod_{v\in A}D_v(z)^{-1}=f(z)\ne 0.$$

The product is the limit over finite subsets with factors equal to one outside $A$. `PartialL.ofEulerProduct` uses this half-plane and a supplied meromorphic continuation to construct a partial function with nonzero germ. When the scales all agree with $k$, `HasEulerProduct.twist` identifies the product of the twisted factors with $f(z+ikt)$ by direct evaluation.

For $T\subseteq A$ finite, a zero denominator at any place in $T$ would make the corresponding inverse zero in Lean, forcing the product limit to vanish. Consequently the finite product of the denominators at $T$ is nonzero. Multiplying the original product by this finitely supported one proves `HasEulerProduct.deplete` on the same half-plane.

Two meromorphic continuations of the same product coincide on the intersection of their half-planes by uniqueness of limits. Their difference has infinite order there, hence everywhere by connectedness. `HasEulerProduct.germ` gives equality on punctured neighborhoods. At common regular points continuity identifies the values and therefore the normalizing ratios. `change_product` uses this argument for the depleted continuation and an independently chosen one for $A\setminus T$. It compares the derivative expressions on an intersection of dense open domains and applies `change_unramified` to derive the splitting identity on each Levi.

The theorem uses the complex conjugate for the opposite ratio. Meromorphic continuation, convergence to a nonzero product on a right half-plane and the two estimates for the continued outside coefficients are hypotheses. No identification of the local polynomials with a particular automorphic parameter is assumed in the proof.
