# Matching simple root values by fixed cocharacters

Let $G$ be a connected reductive group with a split pinning over a field $k$.
Write $T$ for its pinned torus and $e$ for an automorphism of the pinning.
The lemma `correct` gives the torus calculation used in `SpecialCentreProof`
for the inclusion of the fixed torus points in the stable centralizer
(Labesse, *Stable twisted trace formula, elliptic terms*, II.1.5, p. 484).

## Prescribing the pairings

Use the integral Cartan matrix $A$ with rows indexed by simple roots and
columns by simple coroots. For an integral function $f$ on the roots
invariant under the permutation induced by $e$, let $v$ be the adjugate
of $A$ applied to the restriction of $f$ to the simple roots. Then

$$
  \nu = (\det A)\sum_i v_i\alpha_i^\vee,
  \qquad \langle\alpha_i,\nu\rangle = d f(i),
  \qquad d=(\det A)^2>0.
$$

The determinant is nonzero by `RootDatum.DominantMultiple.cartan_det_ne_zero`.
Since $e$ permutes the simple roots and preserves the pairing, the difference
$e\nu-\nu$ pairs to zero with every simple root. Both terms belong to the
coroot span, so `eq_zero_of_mem_corootSpan` kills the difference. This is
`exists_fixed_cocharacter`. The integer $d$ works for every $f$ and the
proof uses no finite order hypothesis on the action on the whole lattice.

## Correcting a fixed point

Suppose $k$ is algebraically closed and $H\subseteq T(k)$ is a subgroup
containing $\nu(k^\times)$ for every fixed cocharacter $\nu$. Given a
fixed point $x$ of $e$ in $T(k)$, the function $i\mapsto\alpha_i(x)$ is
invariant. For each distinct value $a$ taken on the simple roots, apply
the preceding construction to the indicator of $\alpha_i(x)=a$ on all
roots. Evaluate the resulting cocharacter at a $d$-th root of $a$. This
gives a point of $H$ with simple root value $a$ on that fibre and $1$
elsewhere. The product $y$ over the distinct values therefore matches
all the simple root values of $x$.

On $x/y$ every simple root is trivial. The proof of `center_of_simple`
extends this equality to the integral span of the simple roots by
multiplicativity of character evaluation. Every root lies in that span,
so `splitRootKernelCenter` puts the image of $x/y$ in the scheme centre
of $G$ on $k$-points. This proves `correct`.
