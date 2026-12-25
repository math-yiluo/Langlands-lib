# Transfer of the local sharp projections

`sharpProjection` proves `SharpProjectionStatement`. As in the
calculation of X.6.1(i) in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, pp. 1220–1221, every identity is checked on
transfers, and each transfer is checked on the regular rows of the
simultaneous matching. Two stable classes with the same values on the
regular rows are equal: `Determines`, applied to the difference of
representatives, places it in the joint kernel of the stable orbital
integrals.

In `transfer_act`, multiply the transferred row of \(a f\) by
\(\omega_\sharp^e(a)\) and reindex the finite support of the row by the
permutation from `transport`. For a support point \(\gamma\),
`transport` supplies a regular point \(q\) to which \(a\) carries
\(\gamma\), and \(g\in G(F)\) carrying \(q\) to the permuted point. The
first change of point multiplies the transfer factor by
\(\omega_\sharp^e(a)\). The second, rational change by \(g\), multiplies
it by \(\omega_\sharp^e\) of the image of \(g\), which is \(\omega(g)\)
because \(\omega_\sharp^e\) extends \(\omega\). This is exactly the
weight relating the orbital integral of \(a f\) at \(\gamma\) to that of
\(f\) at the permuted point. The reindexed sum is therefore the row of
\(f\), and solving for the transfer of \(a f\) gives the factor
\(\omega_\sharp^e(a)^{-1}\).

The ratio \(\rho\) of two extensions \(\xi\) and \(\chi\) of \(\omega\)
is trivial on the image of \(G(F)\), hence constant on the fibres of the
map to the finite quotient. If the characters agree, the sum of
\(\xi\chi^{-1}\) over a set of lifts is the order of the quotient. If
they differ, choose \(a\) with \(\rho(a)\neq 1\). Translating the lifts
by \(a\) multiplies the sum by \(\rho(a)\) and leaves it unchanged, so
the sum vanishes. Applying this to the transfer of the normalized
average, together with `transfer_act`, gives the selection formula: the
transfer of the projection at \(e\) is that of \(f\) when
\(\omega_\sharp^e=\xi\) and zero otherwise. Since the simultaneous
transfer is injective (`separates`), comparing transfers gives the sum
of the projections over the distinct characters, independence of the
lifts and the eigencharacter \(\xi^{-1}\). If every datum with
\(\omega_\sharp^e=\xi\) had zero transfer of \(f\), the projection would
have zero transfer and so vanish; hence a nonzero projection supplies
such a datum \(e\) with nonzero transfer of \(f\).

For X.6.2(i), pp. 1222–1223, take this datum \(e\). Under the two unit
transfer implications, nonzero transfer at \(e\) forces \(e\) to be
unramified, and then \(K_\sharp\) lies in the kernel of
\(\omega_\sharp^e=\xi\). Under preservation of \(\tilde K\) by
\(K_\sharp\), `pullback` represents \(a f\) by a test whose value at
\(p\) is the value of \(f\) at the point \(q\) to which \(a\) carries
\(p\); the first assertion of `sharpPoints` supplies this \(q\) for
every \(p\). For \(a\in K_\sharp\) and the indicator of \(K\), the two
values agree, so faithfulness of the test values gives \(a f=f\). The
action formula at \(e\) then reads
\(T(f)_e=\xi(a)^{-1}T(f)_e\) with \(T(f)_e\neq 0\), so \(\xi(a)=1\).
The hypothesis that \(K_\sharp\) contains the image of \(K\) is not used
in this argument.
