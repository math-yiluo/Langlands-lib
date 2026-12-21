# A sum of squares on shifted integrals

`CompactTest` is the subtype of compactly supported adelic tests, with smooth infinite slices and open left and right invariances at the finite places. For a finite family $X=(X_i)$ of real tangent directions at the infinite identity, `kernelD` applies the right convolution kernel derivative $\partial_{X_i}$, differentiating left translation by the inverse. The endomorphism `ellipticTest` of this subtype and the scalar `ellipticValue` on functions of the infinite variable are
\[
 \Delta f=f-\sum_i\partial_{X_i}^2 f,\qquad
 L(c)=c(1)-\sum_i(D_{X_i}^2 c)(1).
\]
Here $D$ uses right translation by the parameter itself. The model is $\mathrm{Id}-\Omega+2\Omega_{K_\infty}$ in the proof of Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, Theorem 11.1, near (11.1). The formal calculation works for any finite family, including a family that does not span. Identifying a particular sum of squares with the Casimir combination requires a choice of directions and normalization.

Use `TwistedOrbit`'s conventions $T(f)v=\int z\chi(g)f(g)\rho(g)v\,dg$ and $C_{y,w}(a)=\chi(a)\langle y,\rho(a)w\rangle$. Then `inner_shiftedAction_ellipticTest` gives
\[
 \langle y,T(\Delta f)v\rangle=L(C_{y,T(f)v}).
\]
The proof verifies that the two kernel derivatives preserve the test conditions and closes the domain under finite sums and subtraction. Each vector integrand is Bochner integrable by the isometry bound. Linearity of the integral and of the inner product in the second variable reduces the formula to a single second derivative. Apply `orbitD_shiftedAction` twice and evaluate at the identity.

`Eigenrow` means $L(C_{y,w})=s\langle y,w\rangle$ for every $w$ with one fixed $y$ and scalar $s$. Under this hypothesis `Eigenrow.inner_ellipticTest` transfers $s$ to the integrated action, by taking $w=T(f)v$. The definition uses the total manifold derivative in Lean. It asserts only the displayed equality and does not include differentiability or an eigenvalue bound.
