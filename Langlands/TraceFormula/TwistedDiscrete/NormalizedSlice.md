# The adelic test in fixed-height coordinates

This module derives the product coordinates for the normalized Fourier coefficient of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. It works with the group, origin, character and fixed-height space of `NormalizedDiscrete.Datum`. Write $H=G(\mathbb A)$, $q$ for the invariant projection, $i$ for the inclusion, $A$ for the fixed-height coordinates and $h(g)=q(H_G(a)+H_G(g))$.

## Central section and fibre measure

`Datum.lift` takes $x\in A$ to the unique positive split central point $z(x)$ with $H_G(z(x))=i(x)$. The proof uses `positiveCentreLogEquiv` and $qi=1_A$. Thus $h(gz(x))=h(g)+x$. `Datum.split` bundles the continuous homomorphism $qH_G$ and the central section, in multiplicative notation for $A$.

`Slice B` consists of an s-finite measure $\nu$ on $H$ concentrated on $h(g)=0$, with the property that $(g,x)\mapsto gz(x)$ sends $\nu\otimes dx$ to the chosen adelic Haar measure. Here $dx$ is the inner product volume on $A$. `nonempty_slice` transports the additive Haar structure of that volume to the multiplicative copy and applies `HeightSplit.exists_fibre` to $a$. The coset contains $a^{-1}$, which need not lie in the kernel of the unshifted height.

If $\theta$ preserves the positive centre, the lift is fixed by $\theta$. Indeed its logarithm lies in the fixed space, and the logarithm on this centre is injective. `Datum.action_lift` now uses the normalization of $\xi$ on fixed central points. On the canonical quotient the right translate by $z(x)$ is the identity since this point is central and lies in the subgroup defining the left cosets. Passing to $L^2$ gives triviality on the whole canonical space.

## Integrated operator

Write $\delta$ for the reciprocal central determinant of `NormalizedDiscrete.Datum.test`. For an integrable adelic test $f$, `Datum.splitTest` is

$$F(g,x)=\delta f(gz(x)).$$

Its integrability follows by the measure identity. Its zero slice is $\delta f(g)$, and continuous tests give continuous pullbacks. Let $\rho$ act isometrically on a complex Hilbert space with Haar-measurable orbits in the almost everywhere strong sense and $\rho(z(x))=1$. `Slice.orbit` pulls back each orbit along the measure-preserving map. The result is independent of the second coordinate, so measurability descends to $\nu$ by `AEStronglyMeasurable.of_comp_fst` since $dx$ is nonzero.

`Slice.integrated_eq` identifies the integrated operator for `B.test f p` with `heightTwistedOperator` for $F$ and $\nu$. Apply to a vector, use the isometry to prove integrability, then change variables and use Fubini. For almost every $g$ the height of $gz(x)$ is $x$, and $\rho(gz(x))=\rho(g)$. The inner scalar integral is therefore

$$\int_A e^{-2\pi i\langle x,p\rangle} F(g,x)\,dx.$$

This proves the operator equality before compression. The identity uses general integrable tests and does not require convergence of the integral of traces in $p$.
