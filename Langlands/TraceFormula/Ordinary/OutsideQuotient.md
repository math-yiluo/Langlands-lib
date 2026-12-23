# Products and quotients of partial L-functions

`PartialL.product` takes the pointwise product of a finite family with
a specified scale. `PartialL.quotient` forms a pointwise quotient and uses
the scale of the numerator. The scale records how the resulting function
will be twisted. The Euler product identities here concern the untwisted
values.

Both constructions preserve meromorphy and nonvanishing on a punctured
neighborhood. `PartialL.finiteOrder_product` and
`PartialL.FiniteOrder.quotient` show that they also preserve finite order.
For representations \(F=P/Q\) and \(G=R/S\), the quotient uses numerator
\(PS\) and denominator \(QR\). The identity theorem gives simultaneous
nonvanishing of \(Q,S\) near zero off the center. There \(G\) is also
analytic and nonzero after shrinking the neighborhood, so \(R\) is nonzero.
The cleared quotient identity holds on punctured neighborhoods of all
points by the same local argument. `PartialL.finiteOrder_of_germ` transfers
it to every analytic point of the quotient, including cancellations.
The product proof combines the cleared identities by finite multiplication.

`HasEulerProduct.product` and `HasEulerProduct.quotient` assume equal local
norm parameters and the corresponding polynomial identities at all included
places. The former multiplies the converging products on a common right
half-plane. For the latter, write \(B_v=D_v C_v\) for the denominator
polynomials of the numerator, desired quotient, and divisor respectively.
The Euler product for \(C\) is nonzero there, so every included local
factor is nonzero. Multiplication by the converging product of the inverses
then cancels these factors to give the product for \(D\).

These closure rules are derived from the growth and convergence conditions
in `OutsideGrowth` and `OutsideProduct`. They apply to the outside factors
of Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2
when the local polynomials admit the indicated factorizations.
