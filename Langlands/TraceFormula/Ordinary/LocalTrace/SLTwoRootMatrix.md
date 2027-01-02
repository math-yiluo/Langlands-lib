# Finite matrices for the split orbital Fourier transform

Let $G=\mathrm{SL}_2(F)$ over a nontrivially normed, locally compact ultrametric field, $K$ its integral subgroup and $T$ the diagonal torus. Write $t=\operatorname{diag}(a,d)$, $s(t)=a(a-d)$ and $n(v)$ for the lower shear. For a character $\chi$ of $T$, `rootEntry` separates the two occurrences of the compact argument in `rootDensity` of `SLTwoRootFourier`. Its value at $(x,y,t,v)$ is

$$
 |d|_F\, f(x t n(v)y^{-1})\, b\big(\log\max(\|s(t)^{-1}v\|,1)\big)\,\chi(t).
$$

Here $|\cdot|_F$ is the normalized absolute value, the norm inside the logarithm is the given field norm and inversion at zero returns zero. `rootKernel` integrates over $T\times F$ with the chosen torus measure and the additive measure of unit ball mass one. The definition uses the total Bochner integral. The convergence result `rootDensity_diagonal` concerns the joint integral with $x=y$ and $x\in K$ under the integrability hypothesis on `rootDensity`.

For a compact open subgroup $U$ fixing $f$ on both sides, changing $x,y$ independently within $Ux,Uy$ multiplies the argument of $f$ on each side by elements of $U$. Thus the kernel factors through these cosets. The matrix `rootMatrix` uses the cosets meeting $K$, with each column multiplied by the measure of its intersection with $K$. The trace sums the diagonal kernel with precisely those masses, by `CompactLevel.trace_matrix`.

For a spherical-weight Schwartz test with central character, take Haar measures satisfying the Weil identity and the unit torus normalization of `orbitalFourier_rootDensity`. Assume $b$ continuous with $|b(w(q))|\le 1+\mathrm{scaledWidth}(q)$ for $w=\mathrm{quotientWidth}$. That theorem supplies joint absolute convergence. Interchanging the compact and torus variables by a measure-preserving permutation and applying Fubini gives the integral of the diagonal kernel. Consequently `Uniformizer.trace_rootMatrix` identifies the trace for $\chi=\mathrm{twist}(p)$ with the orbital Fourier coefficient of weight $b\circ w$ at $p$. `Uniformizer.exists_trace_rootMatrix` chooses the level from the test alone. This argument gives a finite matrix formula without identifying the weighted kernel with an intertwining operator.
