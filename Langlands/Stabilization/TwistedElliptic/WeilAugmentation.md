# Dimension shifting the invariant tensors for Weil transfer

Let $G$ be finite, $M$ a $G$-module and $N$ a finite free integral
$G$-lattice. Assume that the class of $a\in Z^2(G,M)$ satisfies
`Tate.IsTateClass`. `Augmentation.invariant_transfer` proves that every
invariant $x\in M\otimes N$ has the form

$$
x=\sum_{g\in G}g v-\sum_{g\in G}B((0,g),y_g),
\qquad
\sum_{g\in G}(g^{-1}y_g-y_g)=0.
$$

Here $B$ denotes `barTensor` from `WeilTransfer`. The result derives
the degree-zero transfer formula from the degree-one formula
`Endoscopy.LocalDuality.finiteTensor`. The integral scalar ring in Lean
is the universe lift of the integers.

## The connecting cocycle

Let $K$ be the kernel of summation on the functions $G\to N$, with
$(sd)_g=s d_{s^{-1}g}$. This is finite free over the principal ideal
domain of lifted integers. For $g\in G$ let $k_g:N\to K$ be the
difference of the inclusions at $g$ and $1$. The identity
$s k_g(n)=k_{sg}(sn)-k_s(sn)$ gives a one-cocycle
$g\mapsto (1\otimes k_g)x$ with values in $M\otimes K$ for invariant
$x$. The definitions of the coordinates and this calculation work over
any commutative ring.

Apply `finiteTensor` to $K$, using `Tate.freeTensorCup` and
`Tate.normZeroCocycle`. Surjectivity gives $d\in K$ of norm zero and
$b\in M\otimes K$ with

$$
g b-b=(1\otimes k_g)x-P_K(d)(g),
$$

where $P_K$ is `Tate.normZeroCochain` for the chosen representative $a$.

## Recovering the bars

Put $y_t=t d_{t^{-1}}$. Their sum is the identity coordinate of the
norm of $d$, and the sum of the $t^{-1}y_t$ is zero because $d\in K$.
Thus `coefficients_cycle` gives the required differential equation.
The $g$-coordinate of $P_K(d)(g)$ is
$\sum_t a(g,t)\otimes g y_t$. Summation over $g$ gives the sum of the
bar tensors by interchanging the finite sums.

Finally, take the $g$-coordinate in the displayed coboundary equation.
Writing $b_g$ for the coordinate of $b$, one obtains
$$
g(x-b_1)-P_K(d)(g)_g=\mathbf{1}_{g=1}x-b_g .
$$
Summing over $g$ and using $\sum_g b_g=0$ proves the formula with
$v=x-b_1$. This last step is `recover`.
