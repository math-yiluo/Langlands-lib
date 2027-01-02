# Change of connected order under a z-extension

Let $K\xrightarrow{k} B\xrightarrow{\pi}H$ be a z-extension of connected reductive groups over a number field. Thus $K$ is an induced central torus and the derived group of $B$ is simply connected. For connected orders $y$ of $B$ and $z$ of $H$, `ZExtensionConnectedOrderStatement` asserts
$$
z=y\,[X_F(K):k^*X_F(B)],
$$
where $X_F$ denotes rational characters. The order is the quotient of the ambient class order by the size of the localization kernel as in `HasConnectedOrder`.

This internal formula is the change of order needed to descend the central torus index formula from groups with simply connected derived subgroup. Its motivation is that the induced kernel gives a bijection on localization kernels. In the class complex of the kernel and cocenter, first class cohomology of the kernel vanishes, while the kernel on second class cohomology contributes the displayed character index.
