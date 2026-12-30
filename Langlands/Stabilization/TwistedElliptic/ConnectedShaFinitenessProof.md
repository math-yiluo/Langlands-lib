# Finiteness of the localization kernel

`connectedShaFiniteness` proves `ConnectedShaFinitenessStatement` from
`ConnectedTamagawaSteps`. This is the Borel–Serre finiteness assertion used
there. For a connected reductive group \(G\) over a number field \(F\), the
classes in \(H^1(F,G)\) that become trivial adelically form a finite set.

The proof uses `finite_shaOne_of_finite_hasseKernel` to reduce the assertion
to finiteness of `NumberFieldHasseKernel F G`. This second kernel uses
scheme cocycles on the geometric cover and tests triviality separately at
each completion.

Choose a z-extension \(H\to G\) through which a central isogeny to \(G\)
factors, using `exists_factored_zExtension`. The derived group of \(H\)
is simply connected. By `finite_of_simplyConnectedDerived`, \(H\) has
finite Hasse kernel. This uses injectivity into the Hasse
kernel of the torus \(H/H_{\mathrm{der}}\), whose finiteness follows from
adelic compactness. The factorization permits `surjective_zExtension` to
lift every class in the Hasse kernel of \(G\) to that of \(H\). The former
set is therefore finite as a surjective image of the latter.

The proof uses only an injection for the adelic comparison. It gives no
formula for the order of the kernel.
