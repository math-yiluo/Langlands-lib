# Diagonal values after refinement of a finite cover

Take fields $k\subset L\subset K$ with $L/k$ finite Galois, a $k$-algebra $A$, and a group scheme $G$ over $k$. Let $m$ be a crossed cocycle on $\operatorname{Gal}(L/k)$ with values in $G(L\otimes_k A)$. Extend its coefficients to $K\otimes_k A$ and evaluate at restrictions to $L$ to obtain the inflated cocycle $M$ on $\operatorname{Aut}_k(K)$.

`Adelic.diagonal_of_refinement` assumes a refinement $e:L\to E$ and an embedding $i:E\to K$ whose composite is the given inclusion. It supposes that on the refined cover the scheme cocycle `tensorCocycle` of $m$ is cohomologous to the base change of a cocycle $\xi$ on $\operatorname{Spec}E$ over $k$. It then produces $v\in G(K\otimes_k A)$ such that for each $\sigma$,

$$
v M_\sigma\,\sigma(v)^{-1} \in \operatorname{im}\big(G(K)\to G(K\otimes_k A)\big).
$$

For the proof, write $a$ for the point of the refined cover given by $i$. Evaluate the cohomology relation at $a$ and its translate by $\sigma$. Their projections are related by $\sigma|_L$, by `GaloisCocycle.arrow_coverMap`. The evaluation lemmas of `CriterionTensorPoints` identify the two cocycle values as $M_\sigma$ and the image of $\xi(i,\sigma i)$. The cochain witnessing cohomology evaluates to $v$ and $\sigma(v)$ by `points_translate`. The twist convention gives $M_\sigma=v^{-1}\xi(i,\sigma i)\sigma(v)$ with the coefficient extension understood.

In `Adelic.finite_diagonal`, $k$ is a number field, $A$ its adeles, $K$ its algebraic closure and $G$ simply connected semisimple. `Adelic.exists_rational_cocycle` from `CriterionAdelicRealization` supplies the finite refinement and the cohomology relation. The extension lemma for embeddings into algebraically closed fields supplies $i$. This is the finite-level step of the adelic degree-one argument for the obstruction criterion of Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2.
