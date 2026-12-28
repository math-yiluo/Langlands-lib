# Scalar restriction and the dimension of a space of functions

For a homomorphism $p:R\to S$ of commutative complex algebras and a
complex-linear map $Ψ:S\to V$, `ScalarRestriction p Ψ` means that for each
$r\in R$ there is a scalar $c$ with $Ψ(p(r)z)=cΨ(z)$ for all $z\in S$.
The intended application takes $p$ to be a finite map of enveloping algebra
centers and $Ψ$ to give the functions obtained by applying central operators.

`exists_range_bound_of_finite` gives a uniform dimension bound for the
ranges of all such $Ψ$ if $p$ is finite. Choose finitely many generators of
$S$ as an $R$-module. By induction over their span, scalar restriction puts
every value of $Ψ$ in the complex span of their images. The number of
generators bounds the dimension independently of the scalars.

`comp_mem_range_of_derivative` uses a finite-dimensional range consisting of
complex-valued functions on $X$. Suppose curves $c_x$ start at $x$ and
along each curve the derivative of $Ψ(z)$ equals $Ψ(wz)$ for a fixed $w$.
Choose a linear section of $Ψ$ onto its range. Composing the section with
multiplication by $w$ and then $Ψ$ gives a linear endomorphism realizing
the derivative. `Langlands.Analysis.function_comp_flow_mem` now shows that
$x\mapsto Ψ(z)(c_x(t))$ lies in the range at every time $t$.
