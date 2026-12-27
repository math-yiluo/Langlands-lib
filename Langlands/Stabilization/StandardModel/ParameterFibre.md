# The parameter fibre product and irreducibility for distinct factors

`ParameterFibreStatement` is a group-theoretic consequence of the description of the parameter group in James Arthur, *The Endoscopic Classification of Representations*, p. 30, (1.4.4). Its applications concern the irreducibility assertion for symplectic standard factors in §4.6, pp. 213–214, and in Chung Pang Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, pp. 140–141, (5.8.2)–(5.8.4) and the discussion before Lemma 5.8.1. It treats the two-block representations under explicit hypotheses on individual L-groups. The type of an invariant form and the comparison of epsilon factors are separate questions.

For surjections $p_k:L_k\to W$ define the group
\[
 P=\{(w,(x_k)_k):p_k(x_k)=w\text{ for all }k\}.
\]
Here $W$ can be the Galois group as in (1.4.4), or the base group of a Weil form. For Arthur the indices run over duality orbits, with one L-group per orbit. The base map $q:P\to W$ and each projection $q_k:P\to L_k$ are onto. For distinct $i,j$, any $x\in L_i,y\in L_j$ with $p_i(x)=p_j(y)$ lift simultaneously. The distinctness is essential. A label and its dual in the same orbit use the same projection.

For nonempty finite coordinate sets $I,J$, take $i\ne j$.

* In the ordinary case let $A,B$ be complex matrix representations of $L_i,L_j$ respectively. Assume `Full` for $A$, meaning that $A(\ker p_i)$ contains either the whole general linear group or all isometries of some invertible alternating matrix. Assume the action of $B$ has no nonzero proper invariant subspace. Then `rectangle`, the representation of $P$ on $I\times J$ matrices given by $X\mapsto A(q_i z)X B(q_j z)^t$, is irreducible. In particular the second hypothesis is on all of $L_j$, which allows the action of a disconnected group in dimension two.
* In the unitary case take an index-two subgroup $E\subset W$. Its preimage $H$ in $P$ has index two. Take unitary blocks on $L_i,L_j$ relative to $p_i^{-1}E,p_j^{-1}E$, each `Paired` and each with first coordinate surjective on the corresponding kernel. For the pulled back blocks $a,b$, every $t\notin H$ and every $\delta^2=1$, `Induced` gives a representation $\rho$ of $H$ on rectangular matrices by
\[
 \rho(h)X=g_a(h)Xg_b(tht^{-1})^t.
\]
Its finite-index induction in the `Representation.coind` model is irreducible and is identified by a linear equivalence with the `UnitaryPairs.act` action of sign $\delta$ on the two opposite rectangles.

These conclusions concern independent factors. They do not assert irreducibility for diagonal squares or Asai representations.
