# A multiplicity bound for compact profiles

Suppose every continuous matrix representation of the subgroup of dimension
\(m\) has intertwiner space into the given Hilbert action of dimension at
most \(Cm\), where \(C\ge 0\). Then `finrank_le_of_profiles` bounds the dimension
of any subspace whose scalar profiles belong to a finite-dimensional space
\(E\) by \(C\dim E\).

The proof uses interpolation to turn the profiles into a single test
representation. Restrict \(E\) to the continuous functions all of whose left
translates lie in \(E\). This retains every profile in question, since a left
translation can be absorbed in the linear form. Choose points \(t_i\) at which
evaluation identifies this smaller space with \(\mathbb C^m\), and call its
interpolation functions \(u_i\). The matrices \(\tau(g)_{ij}=u_i(gt_j)\)
represent translation on evaluation functionals. Their multiplication law
follows by interpolating the translates of \(u_i\).

For each vector \(x\) in the subspace, interpolating all scalar profiles gives
\(\pi(k)x=\sum_i u_i(k)\pi(t_i)x\). Thus sending the standard basis to the
vectors \(\pi(t_i)x\) defines an intertwiner from \(\tau\), which recovers
\(x\) on the fixed input \((u_i(1))_i\). Evaluation there maps the intertwiner
space onto a space containing the given subspace, proving the bound.
