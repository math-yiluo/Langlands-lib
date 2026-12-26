# The central torus enlargement `(G × Z)/Z_L` of IV.2

This module constructs the connected enlargement of Labesse's IV.2 and proves
`enlargement_nonempty`: for a number field \(F\), a quasi-split chart `L`
(group \(G=G^*\), twist \(\theta=\theta^*\)), a closed model `M : StableModel L q`
of the stable centralizer \(I\) and a torus resolution `R : TorusResolution M.i`,
there is an `Enlargement M R` (module `AdelicPrenorm`), provided

- `hI`: the identity component \(I^\circ\) is connected reductive;
- `hZL`: the twisted centre \(Z_L\) (`twistedCenter L.twist`) lies in the range of
  `M.i`;
- `hgen`: every closed subgroup of \(G\) containing the images of \(I^\circ\) and
  of \(Z_L\) contains the image of \(I\).

`hZL` and `hgen` together are `StableModelGenerationStatement` (module
`StableModelGeneration`), the descended form of Labesse's Lemma II.1.4.

## Source

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), §IV.2, p. 513: "let \(Z_0\) be a torus containing a
diagonalizable subgroup isomorphic to \(Z_L\) and let \(L_1\) be the quotient of
\(L\times Z_0\) by \(Z_L\) acting diagonally, similarly let \(G^*_1\) and
\(I^*_1\) be the quotient of \(G^*\times Z_0\) and \(I^*\times Z_0\) by \(Z_L\).
[...] Observe that \(I^*_1\) is the image of \(G^*_{\delta^*}\times Z_0\) and hence
is connected." On p. 514 the tori \(S=T^{\theta^*}\subset T\) enter through the
quotient \(T/S\). The module follows this construction; it takes the enlarged
stable centralizer to be the image of \(I^\circ\times Z\), which is connected by
construction, and identifies its preimage in \(G\) with \(I\) by `hgen`.

## The quotient `H = (G × Z)/Z_L`

- `exists_twistedCenter_torus`: the twisted centre \(Z_L=Z(G)\cap G^\theta\) of
  a connected reductive group has a closed representative `zl : ZL ⟶ G`, and
  `ZL` embeds as a closed subgroup `e : ZL ⟶ Z` of a torus \(Z\). The
  representative is the intersection of the closed representatives of the
  scheme-theoretic centre and of the fixed subgroup; as a closed central
  subgroup of a connected reductive group, `ZL` is of multiplicative type, and
  `multiplicativeTypeTorusEmbedding` gives the embedding.
- `CentralTorusQuotient hG θ` bundles these data with an fppf quotient
  `q : G × Z ⟶ H` by the image of \(Z_L\to G\times Z\), \(x\mapsto(x,e(x))\)
  (`isClosedSubgroup_lift`, `isCentral_lift`: this embedding is closed and
  central). `CentralTorusQuotient.nonempty` produces one by
  `normalSubgroupQuotient`, the quotient of a smooth affine group by a closed
  normal subgroup.
- In the namespace `CentralTorusQuotient`: `j : G ⟶ H` and `z : Z ⟶ H` are
  the two factors followed by `q`. They are monomorphisms and closed subgroups
  (`mono_j`, `mono_z`, `closedJ`, `closedZ`); `z` is central (`central`); the
  preimage of the image of `z` under `j` is \(Z_L\) (`overlap`); the
  multiplication \(Z\times G\to H\) is the quotient map up to the swap, hence
  flat, surjective and locally of finite presentation (`subgroupMultiplication_eq`
  and the instances after it); \(H\) is connected reductive as a central quotient
  of \(G\times Z\) (`reductive`).
- The twist: \(\theta\) fixes \(Z_L\) pointwise (`zl_comp_hom`), so
  \(\theta\times\mathrm{id}_Z\) (`prodTwist`) descends along `q` (`descTwist`,
  by fpqc descent of homomorphisms) to an automorphism `twist` of \(H\), with
  `onGroup : j ≫ twist = θ ≫ j` and `onCenter : z ≫ twist = z`.

## Images of subgroups `A × Z`

For a homomorphism \(a:A\to G\), `prodMap a` is \(a\times\mathrm{id}:A\times Z\to
G\times Z\). Given a factorization of `prodMap a ≫ q` through a closed subgroup
`inc : D ⟶ H`:

- `range_z_le`, `range_le_comap_j`, `twistedCenter_le_comap_j`: \(D\) contains
  the image of \(Z\), and its preimage under `j` contains the image of \(a\) and
  \(Z_L\);
- `comap_q_eq`, `comap_j_eq`: if the images of \(a\) and of \(Z_L\) lie in the
  image of a monomorphism \(k':K\to G\), and \(K\) lies in \(j^{-1}(D)\), and the
  factorization \(A\times Z\to D\) is fppf, then \(q^{-1}(D)=K\times Z\) and
  \(j^{-1}(D)=K\). For \(q^{-1}(D)\subset K\times Z\), a point of \(q^{-1}(D)\)
  is fppf-locally the image of a point \((g,w)\) of \(A\times Z\), so its
  first coordinate is \(a(g)\) times a point of \(Z_L\), by the description of
  the kernel of `q` (`comp_q_eq_one_iff`).

`subImage a hA` is the schematic image of \(A\times Z\to H\) for a connected
reductive \(A\) and a monomorphism \(a\). The kernel of \(A\times Z\to H\) is
central (`kernel_subImageπ_le_center`), so the image is a central quotient of
the connected reductive \(A\times Z\) and is connected reductive
(`subImage_reductive`); it is a closed subgroup (`subImageι_closed`) and the
projection onto it is fppf.

## The enlarged maximal torus

For a torus \(t_0:T_0\to G\), `torusImage t₀ hT₀` is the schematic image of
\(T_0\times Z\to H\); it is a torus (`torusImage_isTorus`, images of tori are
tori) and a closed subgroup. If \(t_0\) is a maximal torus, then:

- \(Z_L\subset T_0\) (`range_zl_le_maximalTorus`) and
  \(q^{-1}(T_H)=T_0\times Z\), \(j^{-1}(T_H)=T_0\) (`torusImage_comap_q`,
  `torusImage_comap_j`);
- `torusCentralizer_torusImage`: \(T_H\) is its own centralizer in \(H\). A point
  of \(H\) centralizing \(T_H\) lifts fppf-locally to \((g,w)\in G\times Z\); as
  \(z\) is central and \(j\) is a monomorphism, \(g\) centralizes \(T_0\), so
  \(g\in T_0\) because a maximal torus is self-centralizing;
- `torusImage_isMaximalTorus`: \(T_H\) is a maximal torus of \(H\);
- `torusIncl` is \(T_0\to T_0\times Z\to T_H\), with
  `torusIncl_spec : torusIncl ≫ torusImageι = t₀ ≫ j`.

## The intersection torus and the quotient `V`

Let \(f_0:S_0\to T_0\) be a homomorphism from a torus, \(s_1:S_0\to A\) a maximal
torus of the connected reductive \(A\), with \(f_0\,t_0=s_1\,a\).

- `sImage` is the schematic image of \(S_0\times Z\to T_H\), a torus and a closed
  subgroup of \(T_H\) (`sImage_isTorus`, `sImageι_closed`).
- `range_sImageι`: it is the intersection of \(T_H\) with the image of
  \(A\times Z\). For the hard inclusion, a point of the intersection lifts
  fppf-locally to \((g,w)\in A\times Z\); it commutes with the image of \(S_0\)
  because \(T_H\) is commutative, so \(g\) centralizes the maximal torus \(s_1\)
  of \(A\), hence lies in it (`maximalTorusCentralizer`).
- `torusV`: a homomorphism \(w:T_0\to Q\) whose kernel is \(T_0\cap K\), for a
  subgroup \(K\supset Z_L\), is trivial on the kernel of \(T_0\times Z\to T_H\)
  after projecting to \(T_0\) (`kernel_torusImageπ_comp`), so
  \(T_0\times Z\to T_0\to Q\) descends to \(v_H:T_H\to Q\) with
  `torusIncl ≫ torusV = w` (`torusIncl_torusV`). If \(w\) is surjective and
  \(Q\) is a torus, \(v_H\) is surjective, flat and locally of finite
  presentation (`torusV_surjective`, `torusV_flat_lfp`).
- `range_kernel_torusV`: under the generation hypothesis of `comap_q_eq`, the
  kernel of \(v_H\) is the image of \(S_0\times Z\). Both have preimage
  \(\{(x,w): t_0(x)\in K\}\) in \(T_0\times Z\), and subgroups of \(T_H\) with the
  same preimage under the fppf cover \(T_0\times Z\to T_H\) coincide.

## Assembly

- `comap_toralCentralizer_eq`: when \(T\) is the centralizer of the toral
  centralizer \(S\) of a homomorphism into \(I\), the points of \(T\) lying in
  \(I\) are those of \(S\). With the exactness in `TorusResolution`, the kernel of
  `R.v` is \(T\cap I\).
- `exists_maximalTorus_identityComponent_le`: the torus `R.T` of a torus
  resolution contains a maximal torus \(S_0\) of \(I^\circ\). The image of the
  maximal torus of the simply connected cover is a torus in \(I^\circ\); it
  extends to a maximal torus of \(I^\circ\)
  (`exists_maximalTorus_extension_of_finiteType`), which lies in the toral
  centralizer and hence in `R.T` (`R.contains`).
- `enlargement_nonempty` takes \(A=I^\circ\), \(a=I^\circ\to I\to G\),
  \(K=I\), \(T_0\) = `R.T`, \(w\) = `R.v`, \(Q\) = `R.V`. The fields of
  `Enlargement` are: `H`, `twist`, `j`, `z` from `CentralTorusQuotient`;
  `I` = `subImage`, with `restrict` from `comap_j_eq`, where the inclusion
  \(I\subset j^{-1}(I_H)\) is `hgen` applied to the closed subgroup
  \(j^{-1}(I_H)\) of \(G\) (`SubgroupPreimage`); `T` =
  `torusImage` of `R.t`, with `restrictT` from `torusImage_comap_j`; `S` =
  `sImage`, with `intersection` from `range_sImageι`; `v` = `torusV`, with
  `quotient` from `torusV_surjective`, `torusV_flat_lfp` and
  `range_kernel_torusV`, and `v_spec` from `torusIncl_torusV`.
