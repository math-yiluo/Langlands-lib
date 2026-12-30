# The Hasse kernel when the derived group is simply connected

`HasseFinite.finite_of_simplyConnectedDerived` treats a connected
reductive \(G\) over a number field \(F\) whose derived group is simply
connected. Write \(q:G\to Q\) for its torus quotient by that group.

The Hasse principle in the adjoint quotient gives a central representative
of every locally trivial class. To see this on the geometric cover, take a
finite Galois representative of the adjoint cocycle and compare it with
the trivial cocycle by `numberFieldHassePrinciple`. Refine back to the
geometric cover. The resulting trivializing cochain lifts to \(G\) over
the algebraic closure because the adjoint quotient is surjective and
locally of finite type. Twisting by the lift gives a cocycle \(\eta\)
whose values lie in the scheme-theoretic center.

To compare two classes with the same image in the Hasse kernel of \(Q\),
represent the first by \(\eta\) and the second by \(\zeta\). Centrality
allows the inner twist by \(\eta\) to have identity charts. Its difference
cocycle is therefore \(\zeta\eta^{-1}\) in \(G\) itself. This cocycle is
locally trivial because both original classes are locally trivial.
Cohomology of their images in the commutative group \(Q\) makes the image
of the difference a coboundary.

Choose a maximal torus of \(G\). Surjectivity of the product of this
torus with the derived subgroup implies that the torus maps onto \(Q\).
The kernel of \(q\) identifies with the simply connected derived subgroup
and is smooth. `Cocycle.isTrivial_of_isTrivial_map_torus` now trivializes
the difference. The two classes coincide by the inner twist comparison.
This proves injectivity on Hasse kernels, and `finite_torus_hasseKernel`
gives finiteness of the target.
