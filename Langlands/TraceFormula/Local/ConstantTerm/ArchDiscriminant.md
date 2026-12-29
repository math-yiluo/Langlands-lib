# Moving determinants at a common regular point

`ArchLevi.discriminant` proves injectivity of $1-A$ on the radical Lie algebra
and compares the two discriminant square roots. Here $A$ is the differential
of `L.action p.val`. The proof uses the algebraic lemmas from
[LeviDiscriminant](../../../Endoscopy/SimultaneousTransfer/LeviDiscriminant.md)
and applies the real and complex normalization from
[ArchimedeanMatching](../../../Endoscopy/Transfer/ArchimedeanMatching.md).

Let $B$ and $D$ be the twisted adjoint differentials at $q=j(p)$ and $p$.
The Levi cocharacter grades $\mathfrak g$ with zero part $\mathfrak m$
and positive part $\mathfrak u$. The lemma `grading_exact` uses the Killing
form $K$ and the centrality of its radical to give the exact sequence

$$
 0 \longrightarrow \mathfrak m \oplus \mathfrak u
   \longrightarrow \mathfrak g
   \xrightarrow{\ X\mapsto K(-,X)|_{\mathfrak u}\ } \mathfrak u^*
   \longrightarrow 0.
$$

The twist identity at the origin gives the Levi square at $p$ by naturality of
inner automorphisms. Differentiating this square and the given radical square
shows that $B$ acts on the first term by $D\oplus A$. Invariance of $K$
identifies the quotient action with the dual of $A^{-1}$.

By `radical_injective`, $A$ has no nonzero fixed vector. In fact, a fixed
radical tangent maps into the Lie algebra of the neutral ambient centralizer
by `fixedTangent`. The centralizer's identity component is a torus by ambient
regularity. Its intersection with the unipotent radical is trivial even on
dual numbers, so the tangent vanishes. The dual quotient also has no nonzero fixed
vectors. Thus passing to the quotient by $\ker(1-B)$ removes only the fixed
Levi directions. Writing $\Delta$ for `movingDet`, the lemma
`movingDet_factor` gives

$$
 \Delta(B)=\Delta(D)\det(1-A)\det(1-A^{-1}).
$$

Finally `factor_abs` uses $1-A=-A(1-A^{-1})$. Taking
$|x|_F=\lVert x\rVert^{[F:\mathbb R]}$ and then the nonnegative square root
leaves $|\det A|_F^{1/2}$ and one full factor $|\det(1-A^{-1})|_F$.
