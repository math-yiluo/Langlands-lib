# Exactness on connected components

`Langlands.Topology.componentGroup_spec` proves `ComponentGroupStatement`.
The projection $q_G$ is surjective by construction of the congruence
quotient. Its kernel is the identity component $G^\circ$ by the equality
criterion for `ConnectedComponents`. The induced homomorphism on
components takes $q_G(x)$ to $q_H(f(x))$ by definition.

Let $f:G\to H$ be a quotient map and suppose $G^\circ$ is open.
Surjectivity of $f$ and $q_H$ gives surjectivity on components.
The inverse image of $U=f(G^\circ)$ is an open subgroup since it contains
$G^\circ$. Hence $U$ is open by the quotient topology. Continuous
translations make every open subgroup closed, so $U$ contains $H^\circ$.
If $f(x)$ lies in $H^\circ$, choose $y\in G^\circ$ with $f(y)=f(x)$.
Then $xy^{-1}$ is in the point kernel and has the same component as $x$.
Conversely every element of the point kernel maps to the identity component.

For the last assertion, the open kernel of $g:G\to B$ is clopen, so it
contains $G^\circ$. Preconnectedness gives the reverse inclusion. The
first isomorphism theorem for $q_G$ and the quotient isomorphism for $g$
now give the comparison through the common quotient by $G^\circ$.
It has the prescribed value on each $q_G(x)$, and surjectivity of $q_G$
forces uniqueness.
