# Smooth slices of parametrized adelic tests

`HasSmoothTestSlices` describes a family $f_z$ with an auxiliary manifold parameter $a(z)$. Near any $(z,b)$ in the product of the parameter space and the finite adelic group, one smooth function $\varphi$ represents the slices
$$
  f_{z'}(x,b') = \varphi(a(z'),x)
$$
for every archimedean point $x$ and every nearby $(z',b')$. A continuous $a$ then gives joint continuity of the family. The parameter space itself need not have a differentiable structure.

This is a local criterion for the uniform regularity in `IsEllipticTestFamily`. Its proof uses the same partial differentiation principle as `AdelicCompactEnvelopingIntegral`, here with the inverse left translation in `rightConvolutionKernelDerivative`. Differentiating $(y,x,t)\mapsto\varphi(y,t^{-1}x)$ in $t$ at the identity in a fixed direction gives a smooth function of $(y,x)$. In the manifold derivative formula the source tangent coordinates remain based at the identity and the target is a vector space. This gives `HasSmoothTestSlices.kernelD`. The finite sum defining `ellipticTest` preserves the condition by intersecting finitely many neighborhoods.

Each derivative is supported in the original topological support by `rightConvolutionKernelDerivative_isTestFunction`. Hence `HasSmoothTestSlices.family` needs a common compact support and a common compact open left level only for the original family. Induction supplies both joint continuity and uniform compact support for all elliptic iterates.
