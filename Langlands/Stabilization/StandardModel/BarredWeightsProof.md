# Proof of the critical coefficients on barred components

`barredWeights` proves `BarredWeightsStatement`, the pointwise
coefficient calculation of Arthur, *The Endoscopic Classification of
Representations*, §5.2, pp. 264–268, (5.2.8), the remark on p. 266 and
(5.2.12)–(5.2.14), and of Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §6.2,
pp. 160–163, (6.2.2), (6.2.6)–(6.2.8) and (6.2.10)–(6.2.14). The source
normalizations are recorded in `BarredWeights.md`. The proof uses only
the hypotheses of the statement.

## The stabilizer and the cancellation

If the outer group is a subsingleton, the stabilizer `outerStabilizer D ψ`
is trivial. Otherwise `InnerLifts` writes each stabilizing representative
$g$ as $y\cdot(y^{-1}g)$ with $y$ in the dual group and $y^{-1}g$
centralizing it. Then $g x g^{-1} = y x y^{-1}$ for every $x$ in the dual
group, so the class of $g$ in `D.Out` is trivial. This proves the first
conjunct.

The second conjunct of `CriticalCoefficientsStatement`, applied to the
actual stabilizer and to `ULift ψ.Components`, gives
$$
\texttt{arthurCoefficient}\,A\cdot\texttt{classicalConstant}(H,\mathcal S_\psi)
 = \frac{1}{2\,|H|\,|\mathcal S_\psi|}.
$$
The universe lift does not change the cardinality.

## Planes

`PlaneBlocksStatement` turns the plane blocks into determinant
coordinates `d`, a rotation homomorphism and finiteness of the scalars.
`PlaneWeightsStatement` then provides a surjection `ρ` from the raw sign
vectors onto the component group that reads `d`. It also gives the elliptic
support, the value of `iPsi` after `barredEquiv`, and the unitary labels.
The raw vectors form a finite set, so the component group is finite. The
outer group is finite by `SimpleTwist`, so both cardinalities are
positive and $c>0$. Pointwise, the cancellation and the `iPsi` value
$2^{-q}$ on `ellipticSet` (zero off it) give the product $c$ or $0$.

In Mok's labels, with trivial outer group, `classicalConstant` is
$|\mathcal S_\psi|^{-1}$. Every component is `loc z` for a label `z`, and
`loc z` is elliptic exactly when $z$ lies in `ell1 q r`. The
`unitaryWeight` identity of `PlaneWeightsStatement` absorbs the order
factor. The unitary part of `CriticalCoefficientsStatement` then gives
$2^{-(q+r-t+1)}$, with $t$ = `tIndex q r`, on `ell1 q r` and $0$ off it.

## A single plane

Let the index type have one element $j$, of multiplicity two. The index
$j$ is active, and its scalar bit `S.z j` is $2=0$ in `Bit`. Each constant
vector lies in `S.raw`: there is no inactive index, and in the special
case the parity sum vanishes because `S.dim j` is even. Thus `Bit` maps
bijectively onto the raw vectors. By `ReadsDeterminants` the kernel of
`ρ` consists of multiples of the scalar vector, here zero, so `ρ` is a
bijection. Hence $|\mathcal S_\psi|=2$. The elliptic criterion requires
the bit at $j$ to be $1$, so exactly one component is elliptic, and there
is one double. With trivial stabilizer the product is
$\tfrac14\cdot\tfrac12=\tfrac18$ on the elliptic class and $0$ elsewhere.

## The connected companion

If the neutral component of the centralizer is the whole centralizer,
every element lies in the identity component. That component is contained
in `componentKernel`, so the component group is trivial. The second part
of `RankOneStatement` gives `ellipticSet = Set.univ` and `iPsi` equal to
$-\tfrac14$. With trivial stabilizer and one component the product is
$\tfrac12\cdot(-\tfrac14)=-\tfrac18$.
