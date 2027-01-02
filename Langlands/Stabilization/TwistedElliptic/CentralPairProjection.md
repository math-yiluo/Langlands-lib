# Projecting a two-term complex along a pullback square

This is a cochain comparison for the ambient class order. Consider a map of complexes $[A\to B]\to[A'\to B']$ in degrees $-2,-1$ with discrete action upstairs. Suppose $B\to B'$ is onto and $A$ is the pullback of $A'$ and $B$ over $B'$. Then `Map.bijective_of_cartesianPair` gives a bijection on total degree-zero classes.

Given a cocycle $(a',b')$, lift $b'$ pointwise by a fixed section to a locally constant cochain $b$. The pair $(a',\partial b)$ defines a unique $A$-valued cochain $a$ by the pullback property. It is locally constant by joint injectivity. The cocycle equation for $a$ holds after both projections, by the equation for $a'$ and the cancellation in $\partial\partial b$.

For injectivity suppose the projected cocycle is the boundary of $(u',v')$. Lift $v'$ to $v$ and combine $u'$ with $\sigma\mapsto b(\sigma)v/(\sigma v)$ to obtain a locally constant cochain $u$ in $A$. Its boundary with $v$ has the correct second component and projects to the prescribed first component. The second cocycle equation and joint injectivity identify the first components as well.
