# Ngô’s nonstandard fundamental lemma and the paired elliptic comparison

The local equality in Ngô 1.12.7 occurs **inside** the proof of the global comparison 8.8.2. The comparison on the good open supplies the local theorem. Going back from local to global gives the comparison on the full anisotropic open. This distinction matters when applying 8.8.2 to the fine stable summands in Halleck-Dubé 17.14.

This note records source statements, mathematical reductions and obligations in passing between conventions. Its references use printed pages.

* N is Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS **111** (2010), 1–169, `ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* HD is C. Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), v1, `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.

## The common rational space

For pinned split reductive groups write $X_i=X^*(T_i)$ and $Y_i=X_*(T_i)$. N 1.12.1–5 (pp. 23–24) and HD 17.1–4 (p. 172) use transpose rational equivalences
$$
 f=\psi^*:X_{2,\mathbf Q}\longrightarrow X_{1,\mathbf Q},\qquad
 g=\psi_*:Y_{1,\mathbf Q}\longrightarrow Y_{2,\mathbf Q}.
$$
They identify the sets of root and coroot lines, including the simple lines. Signs disappear. The examples include simple groups and their duals, with unequal length scales in types $B/C,F_4,G_2$. The arrows here follow N 1.12.1 and the proof of 1.12.6. In the index paragraph N uses the inverse identification.

The [paired root data](../../Langlands/Endoscopy/Nonstandard/PairedRootData.md) use `Langlands.Endoscopy.Nonstandard.Isogeny`, whose `pull` and `push` are $f,g$. For forms one twists both pinnings along **one** $\mathrm{Out}_{12}$-torsor. The action must respect both integral based data on both sides and intertwine the rational equivalences. `CommonAction` encodes this for a finite group acting on the lattices. Geometric realization requires the torsor and descent. With a central torus one must actually check the dual action. The linked page gives a character-preserving involution of the lattice for $\mathrm{SL}_2\times\mathbf G_m$ whose transpose moves a coroot off its line, a caveat to the assertion following HD's character test in 17.3.

Put $L_1=X_1$, $L_2=fX_2$ in $X_{1,\mathbf Q}$ and $m_i=[L_i:L_1\cap L_2]$. The proposed character lattice statements in `Langlands.Ngo.Nonstandard.CharacterLattices` use `Langlands.Ngo.Nonstandard.firstIndex`, `secondIndex` and `GoodPrime`. The following tests serve different purposes.

| Scope | Positive characteristic hypothesis |
| --- | --- |
| N 1.12.5, relative to $\psi$ | $p\nmid m_1m_2$. Equivalently the two lattices have the same $\mathbf Z_p$-span in the common $\mathbf Q_p$-space (HD 17.4). |
| N 1.1 and 1.12.7 | In addition, $p>2h_1$ and $p>2h_2$, where $h_i-1$ is the maximum root height for a nonempty root system. N 1.1 also allows characteristic zero in the general theory. The local residue field here is finite. |
| HD 2.1 and 17.4 | In addition to the lattice test, for each group $p\nmid \lvert W_i\rvert$ and the specified maximal torus has prime-to-$p$ monodromy. On a smooth curve or equal-characteristic trait use the order of the actual image on $X_i$. |

The height bounds imply the Weyl order tests by N 1.1. The monodromy test remains a separate check. For a direct application in HD take the intersection of the ranges. An application to all of HD's range would require a separate argument at smaller primes. Conversely the local assertion in N does not impose HD's extra monodromy test.

Each $m_i$ kills $L_i/(L_1\cap L_2)$. Hence $m_1m_2$ clears both $f$ and $f^{-1}$ and is a unit in the good residue characteristics. Dividing the two integral maps by this unit after extension to a ring $R$ gives inverse linear maps. Agreement on the intersection gives uniqueness. This avoids any use of a field map $\mathbf Q\to R$ in positive characteristic. The $p$-adic criterion follows by flat extension of the two finite quotients, which detects exactly their $p$-primary parts. The proposed names for these comparisons are `DenominatorStatement`, `CharacterComparisonStatement` and `PadicComparisonStatement`.

For N 1.12.4–6 and HD 17.5 one needs conjugation of the Weyl actions, including compatibility of the root and coroot correspondences. A useful check on the rational argument is to compare two reflections with the same negative line. Their product is a shear fixing that line pointwise. It permutes the finite set of root lines, so a positive power fixes each line. In characteristic zero this forces the shear to vanish on the root span. Both reflections fix the annihilator of the coroot span, and the rational character space is the direct sum of these two spaces. Thus one can identify the reflections without choosing a common normalization of root lengths. After extension, take symmetric algebras on characters, take Weyl invariants and descend by the common action. The spectra give $\mathfrak t_1\simeq\mathfrak t_2$ and $\nu:\mathfrak c_1\simeq\mathfrak c_2$. Check the grading for twisting by a line bundle and the discriminant **divisor** for regularity. Products of roots can differ by a unit.

## Local equality and the measure

Take $k$ finite, $\mathcal O=k[[t]]$, $F=k((t))$, the paired forms over $\mathcal O$ and $a_i\in\mathfrak c_i(\mathcal O)$ with $\nu(a_1)=a_2$ and regular semisimple generic fiber. Generic regular semisimplicity comes from N 1.7 and the use of centralizer tori in the paragraph preceding 1.12.7. No regularity of the special fiber is required. For $\gamma$ over $F$ with characteristic $a_i$, transport $dt_i$ through $J_{a_i}\simeq I_\gamma$. Sum over rational conjugacy classes in the stable class with all coefficients one. This is the trivial character in N 1.7.1, with the Kostant representative as base point. Give $G_i(\mathcal O)$ mass one. N 1.12.7 (p. 25) says
$$
 \mathrm{SO}_{a_1}(1_{\mathfrak g_1(\mathcal O)},dt_1)
 =\mathrm{SO}_{a_2}(1_{\mathfrak g_2(\mathcal O)},dt_2),\qquad
 \mathrm{SO}_{a_i}=\sum_{[\gamma]}\int_{I_\gamma(F)\backslash G_i(F)}
 1_{\mathfrak g_i(\mathcal O)}(\operatorname{Ad}(x)^{-1}\gamma)\,dg_i/dt_i .
$$
There is no additional $q$-power. The indicator is on the Lie algebra.

Here is the compatibility to verify using N 1.4.3, 1.12 and HD 17.7. An actual isogeny of split tori uses an integral multiple $nf$ with $p\nmid n$. Twist along the corresponding regular semisimple data. The differential is invertible, so on sufficiently small compact open subgroups the map is an isomorphism. Match Haar masses there and extend by translation. For two choices of $n$, compare their common multiple by composing with prime-to-$p$ multiplication, whose differential has absolute determinant one. This gives the same measure comparison. Changing both centralizer measures by the same factor scales both integrals inversely. Assigning both centralizer maximal compacts mass one independently would require an additional volume calculation.

## From transverse fibers to the full anisotropic open

N 4.18 and 8.8 (pp. 164–165) identify the two Hitchin bases by twisting $\nu$ by the same $D$ and taking sections. Retain the curve, positivity and square-root hypotheses of the Hitchin and counting constructions. In N 8.8 neither center contains a split torus on the curve after extending constants to $\bar k$. The target in 8.8.2, degree by degree on the common anisotropic open, is
$$
 \left({}^p H^n(R f_{1,*}^{\mathrm{ani}}\overline{\mathbf Q}_\ell)_{\mathrm{st}}\right)^{\mathrm{ss}}
 \simeq
 \left({}^p H^n(R f_{2,*}^{\mathrm{ani}}\overline{\mathbf Q}_\ell)_{\mathrm{st}}\right)^{\mathrm{ss}} .
$$
Here $\ell\ne p$, stability means trivial Picard action and the semisimplifications retain arithmetic Frobenius. Neither a relative degree shift nor a Tate twist occurs between the two sides.

**Centralizer correction.** N 4.18.1 needs a map of Picard stacks inducing an isogeny on neutral components. HD 17.10–11 (p. 174) corrects the stronger assertion in its proof about $J_i^0$. For $\mathrm{SL}_3,\mathrm{PGL}_3$ and a non-Galois cubic generic spectral extension $E/F$, the norm-one torus and $(\operatorname{Res}_{E/F}\mathbf G_m)/\mathbf G_m$ are isogenous and can fail to be isomorphic. Use the isogeny on neutral components and justify its extension, including any multiplication needed to handle component groups. The resulting Picard comparison does not identify the Hitchin fibrations.

1. **Transverse open, N 8.8.3–5.** On $\mathcal A^\diamond$ use smooth proper cohomology. By 4.7.7 and 8.1.6–7 the stable trace is the point count of the abelian variety associated with the neutral Picard component. The two varieties are isogenous over the finite field, hence have equal counts over every finite extension. Use geometric Frobenius in the trace convention of 8.1.1. As in 8.5.4, retain alternating signs and pass to all powers of Frobenius. Purity separates degrees on the smooth open after accounting for the common base dimension. Chebotarev gives equality up to arithmetic semisimplification there.
2. **Good open, N 8.8.6.** N 7.8.3 gives full support for each geometrically irreducible stable constituent **meeting the good open**. Compare the intermediate extensions there. The statement in 7.8.3 uses the pointed cover. For the unpointed application justify passage of the trivial summand under étale pullback and detection of support over the locus where a pointing is available, varying the auxiliary point if necessary. The trace comparison in 8.8 itself uses the unpointed base. Do not infer an arithmetic isomorphism downstairs merely from an isomorphism after forgetting Frobenius or passing to a cover.
3. **Local consequence, N 8.8.7.** The reference to 8.6 calls for a paired globalization. Reduce split central directions compatibly, globalize the common twist with the prescribed local restriction and a splitting at infinity, and use N 3.5 to fix jets working on both sides over finite extensions. Choose a square $D$ with degree exceeding the interpolation bound $rN+2g$ of 8.6.4 and with both bad-locus thresholds above the local defects. Impose transversality elsewhere. Compare the stable counts by the product formula 4.15.1 and its counting version in 8.4. Cancel the common global factors and nonzero auxiliary local factors with the compatible measures. The large-extension argument of 8.6.6–8 requires the identities for all sufficiently large degrees. Apply 8.1.14 to return to degree one and 8.2.5 to convert to orbital integrals. The paired versions of these reductions, especially the centralizer mass comparison, need justification beyond the ordinary argument.
4. **Global consequence, N 8.8.8.** Now apply the local equality at every place and reverse the product calculation as in 8.7. This gives stable trace equality on the anisotropic open over all finite extensions. Recover the graded arithmetic semisimplifications using purity and the sheaf trace criterion. N 8.8.9's stronger intermediate-extension assertion invokes the conjectural codimension bound 7.8.1. It is outside this route.

## What HD 17.14 uses

Over the finite field $k_0$ of HD §15, fix the split pointing at infinity. HD 17.10 identifies the pointed bases, corresponding Levi loci and monodromy actions via the pairing. Under the anisotropic-center hypotheses identify the pointed elliptic locus with the relevant pullback of the anisotropic locus. Compatibility on the elliptic locus is automatic in HD's sense (p. 125, footnote 2). Check the restriction of the fibration there, the action of the symmetry group, and that the trivial Picard summand pulls back to the **fine** character $1$ in HD 12.34. Apply N 8.8.2 to obtain the arithmetic semisimplified comparison there. This is distinct from HD 14.10, whose ordinary endoscopic summands have perverse degree shift $[-2r_s]$ and twist $(-r_s)$.

In HD 17.14, equation (17.2.2), the trace is of $\tau^{-1}$ for arithmetic $\tau$, on stalks of the intermediate extensions from the elliptic locus. Intermediate extension need not be exact. To move semisimplification past it, HD uses 14.8–9 on the good locus to exclude simple boundary factors for the relevant summands of the truncated fibration. Check that support input and the degree convention of 14.9 (shifted by the dimension of the truncated space) before using the unshifted grading of (17.2.2). Trace is additive on the resulting classes.

The equality of those traces is the paired elliptic input. HD 15.17, 17.7 and 17.12–14 then require separate comparisons of real measures, centralizer masses, component groups and covolumes, as well as reduction of split centers. In 17.8–9 the coefficient is the full-group relative index divided by the Levi relative index on invariant **coroot** lattices, transporting side 1 into side 2. For $M_i=G_i$ the two indices cancel. For proper Levis neither this coefficient nor the splitting and local argument is furnished by N 1.12.7. See [the weighted comparison](weighted-fundamental-lemma.md) for the coefficient direction, characteristic restrictions and additional globalization issues.
