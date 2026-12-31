# Adapted tangent bases

The linear algebra in `exists_adaptedParameters` concerns an ambient surjection
$p:B\to H$ of vector spaces. Suppose $w,u,v$ identify parameter spaces with
its kernel, the full preimage of a subspace, and the subspace itself. Choose a
linear right inverse $s$ and take $(a,b)\mapsto w(a)+s(v(b))$. Its projection
is $v(b)$, hence it lands in the image of $u$ and is injective. Subtracting
the lift of the projection leaves a kernel vector, which proves surjectivity
onto that image. Pulling back along $u$ gives the required change of parameters.

`exists_kernelBlock` takes two families over a commutative ring that agree on
the kernel columns. Subtract the prescribed quotient combination from each
remaining column. Each difference is a kernel vector and so is a linear
combination of the common columns. The coefficients give the upper right
block, and splitting the sums along the two index sets gives the full matrix
identity used for the trace comparison.
