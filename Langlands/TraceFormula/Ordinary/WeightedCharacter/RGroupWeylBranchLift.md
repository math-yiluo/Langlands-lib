# A local lift of factored comparison operators

`RGroup.WeylBranchLiftStatement` is an algebraic and topological step in
passing from Weyl comparisons on product inductions to operators on single
inductions. It uses complex vector spaces of arbitrary dimension. Only the
parameter space and the scalar field need topologies.

At every parameter $t$ let $T_t$ be an equivalence of two external tensor
products of representations of $G$, with both source factors nonzero.
Suppose it maps $x\otimes y$ to $f_t x\otimes g_t y$ for linear maps
$f_t,g_t$. Test the inputs by families $v_t(h),w_t(l)$ exhausting the
respective spaces at the base point $o$. Evaluate the outputs by linear
maps $a_t,b_t$ into fixed spaces $A,B$, each map nonzero at $o$. Assume
that all algebraic linear functionals of
\[
 (a_t\otimes b_t)T_t(v_t(h)\otimes w_t(l))
\]
are continuous in $t$ for every pair of tests.

Then one can factor $T_t=U_t\otimes D_t$ everywhere by representation
equivalences so that all scalar linear evaluations of $a_t U_t v_t(h)$
are continuous on one open neighborhood of $o$. At each parameter the
first factor differs from the first factor of any linear factorization
by multiplication by a nonzero scalar.

The motivating tests are fixed compact pictures of the induced representation
and of the induction of the smooth dual, with evaluation at the identity on
the target. The scalar freedom comes from reciprocal rescaling on the two
factors. A nonzero coefficient of the evaluated product at the base point
allows one to choose a scale locally, without assuming irreducibility of
the induced representations or global continuity of either factor.
