# Restricting an open group projection

`RestrictedProjection` packages the two homomorphisms needed for local product charts. Suppose $i:H\to X$ embeds the kernel of a continuous open homomorphism $p:X\to Y$, and the embeddings $a:A\to X$ and $b:B\to Y$ satisfy $a(A)=p^{-1}(b(B))$. The restricted projection $q:A\to B$ and the inclusion $j:H\to A$ obey $bq=pa$ and $aj=i$.

`exists_restrictedProjection` constructs both maps by inverting the embeddings on their ranges. Continuity and the embedding property follow by composition with $b$ and $a$, respectively. The equations and injectivity identify the image of $j$ with the kernel of $q$. For an open subset $V$ of $X$ the inverse image hypothesis gives
$$
q(a^{-1}(V))=b^{-1}(p(V)).
$$
This proves openness in the induced topology. When $A$ and $B$ are subgroups, `RestrictedProjection.parameters` applies `kernelParameters_of_embedding` to transport a parametrization of $H$ to the restricted kernel.

The local openness argument uses the continuous homomorphic section $s$ of a projection $q$. For every $x$, the continuous function $y\mapsto x s(q(x)^{-1} y)$ lifts $y$ and sends $q(x)$ to $x$. Thus the image of each open neighborhood of $x$ contains a neighborhood of $q(x)$. One-place insertion supplies the section for evaluation at a place. Finally `isOpenMap_placeMap` uses naturality of evaluation, its continuity and surjectivity on the source, and its openness on the target to descend openness of an adelic map to local points. These are internal topological group arguments for the local slice construction.
