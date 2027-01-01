# Trace class of a cuspidal kernel on a fundamental domain

Let $A$ be a semisimple group scheme over a number field $F$ with affine
underlying scheme and locally of finite type structure morphism. Set
$G=A(\mathbb A_F)$ and $\Gamma=A(F)$, viewed as the rational subgroup of
$G$. Fix a Haar measure $m$ on $G$ and a fundamental domain $D$ for left
translation by $\Gamma$. Write $dm$ for the restriction of $m$ to $D$.

`SemisimpleCuspidalKernelStatement` takes a compactly supported continuous
complex function $f$ on $G$ satisfying `IsAdelicTestFunction`, which
includes archimedean smoothness and finite open subgroup invariance on
both sides. It assumes that
$$\int_{N_P(\mathbb A_F)} f(xny)\,dn=0$$
for every proper rational parabolic $P$ and every $x,y\in G$. The radical
and its Haar measure are the ones from `properRationalParabolicRadicals`
and `properParabolicHaarMeasure` using `parabolicDynamic`.

The conclusion is that every bounded complex linear operator $T$ on
$L^2(G,dm)$ with
$$(T\varphi)(x)=\int_G\left(\sum_{q\in\Gamma} f(x^{-1}qy)\right)
   \varphi(y)\,dm(y)$$
for $dm$-almost every $x$ for each $\varphi$ is trace class. The exceptional
set may depend on $\varphi$.

This is a domain version of the cuspidal image and trace-class results
`groupSchemeCuspidalImage` and `groupSchemeFullAEL2CuspidalSpectral`.
Semisimplicity makes the split central component trivial. To use these
results one needs to relate the quotient action to the kernel on $D$ and
account for the choices of Haar normalization. The conclusion is designed
to verify the trace-class clause of `GaugeLevel.IsAwayFactor` when the
inserted subgroup indicators give tests with the stated vanishing. The
choice of such factors and the matching of their nonidentity integrals
are separate questions.
