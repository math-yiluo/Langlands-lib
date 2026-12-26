# The finite quotient in the finer decomposition

`SharpQuotientStatement` gives the character calculation used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.2, pp. 1243–1244. The inputs are those of `Sharp.GlobalAction`. In particular each local sharp group has a specified finite abelian quotient with kernel the image of the local group under the rational map to the sharp group.

On p. 1244 the printed formula is
\[
 H:=G_\sharp(F_V)/G(F_V)(G_\sharp(F)K_\sharp^V\cap G(F_V)).
\]
The last group in the intersection also appears as \(G(F_V)\) on p. 1243. Put \(P=G_\sharp(F_V)\), \(I=\operatorname{im}G(F_V)\), \(B=G_\sharp(F)K_\sharp^V\), viewing \(P\) in the adeles by extension by one. Reading \(G(F_V)\) by its image gives \(I(B\cap I)=I\). Thus `LocalQuotient` models the printed \(P/I\). `coordinates` maps `Displayed D V` onto it with kernel precisely the products of local images.

There is a second useful quotient \(P/I(B\cap P)\), obtained if the intersection is taken with the displayed **sharp** group. A rational sharp point can be moved into \(P\) by multiplication by the outside compact exactly when it is integral off \(V\). `integralPoints` imposes this condition and `diagAt` records its coordinates in \(V\). `HV` divides `LocalQuotient` by the image of this diagonal map. The statement asserts finiteness and surjectivity and describes the kernel explicitly. For each element in this larger kernel one rational point works at all the displayed places, up to multiplication by local images of \(G\).

The kernels can differ. For ordinary \(\mathrm{SL}_2/\mathbb Q\) with sharp group \(\mathrm{PGL}_2\), the class of \(\operatorname{diag}(-1,1)\) is rational and integral off \(V\) for standard outside compacts. At the real place its determinant has negative sign, unchanged by scaling, so it cannot come from \(\mathrm{SL}_2(\mathbb R)\).

`evalAt` multiplies the components in \(V\) of an automorphic character unramified outside \(V\). It is trivial on `diagAt`. Two such characters \(\xi,\chi\) restrict to the same \(\omega\) on \(G\), so their ratio evaluated on a lift depends only on its class in `HV`. If `Large V` holds, the normalized sum of the ratio over any system of lifts is \(1\) for \(\chi=\xi\) and \(0\) otherwise.

Every fibre of \(P/I\to P/I(B\cap P)\) is a coset of the residual diagonal and has the same size. The final assertion equates `printedMean` and `mean` for every function constant on these fibres, with arbitrary lifts for both quotients. This applies in particular to the character ratios, even for nontrivial \(\omega\) when the individual characters need not descend.
