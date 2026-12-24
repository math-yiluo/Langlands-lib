# Convolution of normalized Levi sections in Iwasawa coordinates

Let $\phi$ be an inducing form, $f$ a smooth compactly supported adelic test and $s_\phi$ the continuous Levi-valued function `leviAt` on the ambient adelic group. Its values lie in the canonical $L^2$ space of the Levi quotient. Define `leviConvolution` by
\[
   (s_\phi * f)(x)=\int_{G(\mathbb A)} f(y)s_\phi(xy)\,dy.
\]
Here the integration uses the ambient Haar measure of the integrated right action.

`leviConvolution_eq_kernel` assumes that each normalized compact restriction is represented by a vector $v(t)$ of the discrete Levi subspace. For every compact point $k$ it proves, in the ambient Levi $L^2$ space,
\[
   (s_\phi * f)(k)=\int_K T_{0,f}(k,t)v(t)\,dt,
\]
where $T_{0,f}$ denotes `parabolicKernelEntry` at spectral parameter zero and $dt$ is Haar probability. The identity only uses the stated pointwise identification of $v$. It does not require a trace estimate or prove that the restrictions belong to the discrete spectrum.

For the proof, left translation replaces the integrand by $f(k^{-1}y)s_\phi(y)$. This continuous function has compact support. The auxiliary formula `integral_iwasawa` pulls a Bochner integral back by the Iwasawa product measure identity `map_iwasawaProduct`. Fubini places the compact integral on the outside and the Levi integral on the inside. Removing the density from the Levi measure puts the inverse modulus into the integrand. At $y=u m t$, `leviAt_iwasawa` supplies the positive half power of the modulus and the Levi right action on $v(t)$. Combining the powers gives the inverse half power in the kernel.
