# Gluing the extensions by truncation

`centralSchwartzExtension` proves `CentralSchwartzExtensionStatement`.
The proof defines the extension as a limit along truncations and checks
it level by level.

**Refining levels.** For compact open subgroups \(J\le K\), every
\(K\)-bi-invariant test is \(J\)-bi-invariant, and the inclusion of
level \(K\) into level \(J\) preserves each defining seminorm
\(\nu_r\). It is therefore a continuous linear map (the private
`refineLevel`). Since every central Schwartz test has some level and
the intersection of two compact open subgroups is compact open, any two
tests have a common level \(K\cap K'\) (the private `common_level`).

**Truncation at a level.** Let \(J\) be a level contained in \(K_0\),
so that \(\sigma\) is \(J\)-bi-invariant. For a test \(f\) of level
\(J\) put \(u_n=\mathbf 1_{\{\sigma\le n\}}f\) (`truncate σ n f`). Then
\(u_n\) is again of level \(J\): it is \(J\)-bi-invariant by
`IsBiInvariant.truncate`, it keeps the \(\zeta\)-equivariance under
\(C\) because \(\sigma\) is invariant under left translation by \(C\),
and its seminorms are finite by `nu_truncate_le`. The topological
support of \(u_n\) lies in the closed sublevel set \(\{\sigma\le n\}\),
hence in \(CD_n\) for a compact \(D_n\), so \(u_n\) has compact support
modulo \(C\). The estimate `nu_sub_truncate_le` gives
\[
 \nu_r(u_n-f)\le (1+n)^{-1}\nu_{r+1}(f)
\]
for each \(r\), so \(u_n\to f\) in level \(J\) (the private
`approximate_level`).

**The extension.** Choose, for each compact open \(K\), a continuous
linear map \(L_K\) on level \(K\) agreeing with \(T\) on tests of
compact support modulo \(C\). Define \(U(f)\) as `limUnder` of the
sequence \(T(u_n)\) with \(u_n=\mathbf 1_{\{\sigma\le n\}}f\). For a
test \(f\) of level \(K\), put \(J=K\cap K_0\) and regard \(f\) as a
test of level \(J\). Then \(T(u_n)=L_J(u_n)\) for all \(n\), and
\(L_J(u_n)\to L_J(f)\) by continuity of \(L_J\). As \(W\) is
Hausdorff, \(U(f)=L_J(f)\). So on level \(K\) the map \(U\) is the
continuous linear composite of the inclusion into level \(J\) with
\(L_J\). Additivity and homogeneity of \(U\) follow by writing two
inputs at a common level. Continuity follows from the inductive limit
property `CentralSchwartz.continuous_iff_continuous_comp`. If \(f\)
has compact support modulo \(C\), then \(U(f)=L_J(f)=T(f)\).

**Uniqueness.** Let \(B\) be another continuous linear map agreeing
with \(T\) on tests of compact support modulo \(C\). For a test \(f\)
of level \(K\), the truncations \(u_n\) at level \(J=K\cap K_0\) have
compact support modulo \(C\), so \(B(u_n)=T(u_n)\). Since
`CentralSchwartz.continuous_ofLevel` makes the map from level \(J\)
into the central Schwartz space continuous, \(B(u_n)\to B(f)\). Hence
\(B(f)\) is the limit of \(T(u_n)\), which is \(U(f)\) because \(W\)
is Hausdorff.
