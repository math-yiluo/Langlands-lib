# The Levi test for an individual kernel value

In an Iwasawa chart with inclusion $i$, fix compact arguments $k,l$, a
continuous density $\delta$, a continuous compactly supported ambient test
$f$ and a unipotent measure finite on compact sets. `entryTest` is the
compactly supported continuous function
$$
a_{k,l}(m)=\delta(m)\int_U f(k^{-1}i(m)ul)\,du.
$$
`kernel_eq_integral_entryTest` identifies the kernel value at $(k,l)$ for
weight $\delta\chi$ with the integral of $a_{k,l}\chi$ against the Levi
measure. Here the Levi and unipotent measures are s-finite and finite on
compact sets. The compact support box for the inducing kernel gives both
compactness for the partial integral and integrability for Fubini.

For a chart of adelic groups with algebraic inclusion and smooth groups,
`smooth_entryTest` treats adelically smooth $f$ and $\delta$. Restrict the
unipotent integral to the compact projection of the support box. Apply
`smooth_average` to the left and right translates $k^{-1}$ and $ul$, then
multiply by the smooth density.

For the upper chart of split $\mathrm{SL}_2$ over a number field with
maximal compact at infinity, `normalizedOp_entry_mem` gives the following
consequence. Fix an ordinary test and a Hecke character $\chi$. Every complex
linear subspace of functions of the real twist containing `testTransform` of
all smooth compact torus tests for $\chi$ contains every fixed matrix entry
of `normalizedOp`. Indeed, the normalized density is smooth and each kernel
value is such a transform. Use both compact finiteness properties of the
ordinary Hecke test to apply `operator_entry_mem`.

This internal calculation reduces the matrix entries used with the outside
factors of Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2,
pp. 42–45, to scalar torus transforms. It does not assert a uniform estimate
as the ambient test varies.
