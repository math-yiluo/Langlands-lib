# Finite order under deletion of Euler factors

`Langlands.TraceFormula.Ordinary.OutsideDepletion` shows that the finite-order hypothesis used to estimate the coefficients in James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8) and Lemma 3.2, pp. 42–45, need only be checked at the initial set of omitted places.

## Entire factors

The complex exponential has finite order since $|\exp z|=\exp(\Re z)\leq\exp(\|z\|)$. The class of entire functions of finite order contains constants and is closed under addition, multiplication and natural powers. Polynomial induction and affine substitution therefore give `EulerBlock.finiteOrder` for each denominator $D_v(z)=P_v(\exp(-z\log q_v))$. Their finite product $H$, `PartialL.depletionFactor`, also has finite order.

## Transfer of the growth condition

A representation $P=FQ$ on punctured neighborhoods suffices for `PartialL.FiniteOrder` by continuity at analytic points. Thus the condition depends only on the punctured germs. Given the representation for $F$, multiply the numerator by $H$ to obtain a representation for $FH$. Conversely, given a representation for $FH$, multiply its denominator by $H$. The new denominator is nonzero somewhere since the old denominator and each local polynomial factor are nonzero on a punctured neighborhood of zero. This proves `PartialL.finiteOrder_deplete_iff` even when a zero of $H$ cancels a pole.

`PartialL.finiteOrder_change_iff` transfers the equivalence to any continuation of the depleted Euler product by uniqueness of the punctured germs. `change_of_initial_growth` deduces the coefficient splitting identity from compatible Euler products and growth of the original partial functions. `change_depleted` gives the same identity for the explicit construction $FH$ without an infinite product hypothesis. Both results pair the opposite root with the conjugate ratio on the imaginary axis. Neither proves finite order for the initial automorphic functions.
