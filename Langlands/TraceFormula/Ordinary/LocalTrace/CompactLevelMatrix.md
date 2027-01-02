# Matrices of kernels at a compact open level

For compact open subgroups $K,U$ of a topological group $G$, the right
cosets $Ux$ intersecting $K$ cut out a finite partition of $K$. The
label of $x$ is $x^{-1}U$, so two labels agree exactly when
$xy^{-1}\in U$. `Index` is the image of $K$ under this map. It is finite
because the map is continuous and the target discrete. There is no
inclusion assumption on $K$ and $U$.

Take a Borel measure $dg$ finite on compacts. For each label $i$ choose
$x_i\in K$ with that label, and write $m_i$ for the measure of its cell
inside $K$. `matrix` assigns to a complex kernel $A$ the matrix
$M_{ij}=m_j A(x_i,x_j)$. `mulVec_matrix` proves that

$$
 (M(v(x_j))_j)_i=\int_K A(x_i,y)v(y)\,dg(y)
$$

when $A(x,\cdot)$ and $v$ are constant on the level cosets. If the diagonal
$x\mapsto A(x,x)$ is constant on those cosets, `trace_matrix` gives

$$
 \operatorname{tr}(M)=\int_K A(x,x)\,dg(x).
$$

These internal integration identities describe the finite matrices used
for compact averages of bi-invariant tests. `integral_eq_sum` expands a
function constant on level cosets as a finite linear combination of the
measurable cell indicators almost everywhere for $dg|_K$. The two formulas
follow by inserting the matrix entries and applying this identity to the
row integrand and the diagonal respectively.
