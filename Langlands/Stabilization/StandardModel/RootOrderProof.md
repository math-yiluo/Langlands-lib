# The reflected quotient for shifted standard factors

`Langlands.Stabilization.StandardModel.rootOrder` proves both parts of
[`RootOrderStatement`](RootOrder.md). The argument uses the prescribed
leading terms, so it also covers poles and makes no assumption on the
values assigned to the functions at the poles.

## Equal orders

Write $k_j=n+1-2j$ and let $L_{A,n}$ be the product of $L_A(k_j/2+z)$
for $0\le j<n$. Set $b_{A,n}=\sum_j a_{k_j}$ and
$C_{A,n}=\prod_j c_{k_j}$ for the orders and leading coefficients of $A$.
`shifted_leading` multiplies the limits in `Factor.leading` using
`tendsto_finsetProd`. On the punctured neighbourhood, `product_power`
combines the integer powers by `zpow_add₀`, giving
$$
\frac{L_{A,n}(z)}{z^{b_{A,n}}}\longrightarrow C_{A,n}.
$$
Each coefficient is nonzero, hence so is the product.

Negation preserves the punctured neighbourhood of zero. Consequently,
if $g(z)/z^a\to c$, then `reflected_leading` gives
$$
\frac{g(-z)}{z^a}=(-1)^a\frac{g(-z)}{(-z)^a}\longrightarrow (-1)^a c.
$$
Equal order functions give $b_{A,n}=b_{B,n}=b$. The proof of `quotient`
divides the reflected limit for $B$ by the limit for $A$ and cancels the
common nonzero power $z^b$. Thus
$$
\frac{L_{B,n}(-z)}{L_{A,n}(z)}\longrightarrow (-1)^b\frac{C_{B,n}}{C_{A,n}}.
$$
This includes $n=0$, when both products are empty and the limit is one.

## Self-dual factors

For $B=A$ the coefficients cancel. To identify the sign at the centre,
`centre` divides the functional equation by $z^{a_1}$ on the punctured
neighbourhood. The left side tends to $c_1$. Continuity of $\varepsilon$
at $1/2$ and `reflected_leading` give the limit of the right side.
Uniqueness of limits yields
$$
c_1=\varepsilon(1/2)(-1)^{a_1}c_1.
$$
Since $c_1\ne 0$ and $((-1)^{a_1})^2=1$, the central sign is
$(-1)^{a_1}=\varepsilon(1/2)$.

Write $b_n=b_{A,n}$. The doubled shifts for $n+2$ begin with $n+3$,
continue with the shifts for $n$, and end with $1-n$. The first term has
order zero by `Factor.outside`. Separating the first and last summands
in `total_step` therefore gives
$$
b_{n+2}=b_n+a_{1-n}.
$$
In particular $b_1=a_2$, $b_2=a_1$ and $b_3=a_2+a_0=2a_2$ by
`Equation.ends`. For $n\ge 2$ the last shift is negative, so
$b_{n+2}=b_n$. Starting with dimensions two and three, `parity` uses
`Nat.twoStepInduction` to propagate the two signs. Finally `selfDual`
handles dimension one separately. For positive $n$ the limit is
$\varepsilon(1/2)$ when $n$ is even, $(-1)^{a_2}$ when $n=1$, and one
for odd $n\ge 3$.
