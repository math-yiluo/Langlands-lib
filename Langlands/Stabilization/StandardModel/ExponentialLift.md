# Real lifts of exponential curves

`ExponentialLift.lift_deriv` constructs a differentiable lift through
the identity of $t\mapsto\exp(tW)$ for a real parameter $t$ and a
tangent vector $W$ downstairs. This is an auxiliary result for
transporting the polynomial root condition through a finite central
quotient of eligible matrix groups.

Write $k$ for the kernel order. The $k$th power of a lift of $y$
depends only on $y$, since the kernel is central and annihilated by
$k$. This defines a continuous function downstairs by the quotient
topology. Composing with the original one-parameter group at $t/k$
gives a continuous lift through the identity. Two continuous lifts
on a preconnected parameter space agreeing at zero coincide, by
taking their quotient into the finite kernel. Comparing translates
therefore proves the homomorphism law for the lift.

For a continuous matrix one-parameter group $f$ put
$F(s)=\int_0^s f(t)\,dt$. The quotient $F(s)/s$ tends to the identity
and is invertible for some nonzero $s$. The identity
$$f(x)F(s)=F(x+s)-F(x)$$
and the fundamental theorem of calculus give differentiability.
`TangentExp.tangent_of_deriv` puts the derivative at zero in the
polynomial tangent space of the source.
