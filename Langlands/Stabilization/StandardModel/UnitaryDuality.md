# Duality for conjugate tensor products

`UnitaryDualityStatement` gives invariant pairings for the unitary standard blocks, including the signs of the forms in the self-dual cases. This is a derived matrix calculation for Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, p. 140, the duality relation following (5.8.4) and the splitting (5.8.6), p. 141, the discussion of types before Lemma 5.8.1, and the involution of (5.8.9). For the parity convention see §2.2, pp. 11–12, (2.2.4)–(2.2.6).

## Conjugate-dual coordinates

Let $a,c$ be `UnitaryPairs.Block` data of the same size with coordinates $(g_a,u_a),(g_c,u_c)$ on $\Gamma$. If $H$ has index two and $t\notin H$, `Conjugate a c t A` requires an invertible matrix $A$ satisfying
\[
 g_a(t^{-1}ht)^t A g_c(h)=A\qquad(h\in H),
\]
where the superscript $t$ on a matrix denotes ordinary transpose. This uses the representative convention of §2.2. In §5.8, p. 140 the conjugation in the tensor product is instead $h\mapsto tht^{-1}$. Working with the two coordinates of each block accommodates both conventions, with no order-two requirement on $t$.

There exist invertible $P,R$ with $P=A g_c(t)$ satisfying `Dual a c P R`. That condition means that the pair
\[
 (g_a(x)^t P u_c(x),\ u_a(x)^t R g_c(x))
\]
is $(P,R)$ on $H$ and $(R,P)$ off $H$. If $a=c$ and $A^t=\epsilon A g_a(t^2)$ as in (2.2.6), then $R=\epsilon P^t$.

## Invariant forms

Let $a,c$ have coordinate set $I$ and $b,d$ have coordinate set $J$. For $X$ of shape $I\times J$ and $Y$ of shape $J\times I$ put
\[
 C_{P,S}(X,Y)=b_{P,S}(X,Y^t),
\]
where $b$ is `TensorDuality.pair`. This is `cross`. For invertible matrices $P,R$ on $I$ and $Q,S$ on $J$, `twins` is the nondegenerate form
\[
 C_{P,S}(X_1,Y_2)+C_{Q,R}(X_2,Y_1)
\]
on the space of opposite blocks. Given `Dual a c P R` and `Dual b d Q S`, it pairs the action for $(a,b)$ with the action for $(c,d)$ invariantly. The single square form `square` is $C_{P,R}$ and is nondegenerate. Under the first duality hypothesis it pairs the actions for $a$ and $c$ on their diagonal blocks. Both assertions use `UnitaryPairs.act` with the same sign $\delta$, $\delta^2=1$, on the two arguments. Thus the diagonal calculation applies to each of the two Asai actions identified by `UnitaryPairsStatement`.

If $R=\epsilon P^t$ and $S=\epsilon' Q^t$ with both scalars squaring to one, exchanging arguments multiplies `twins` by $\epsilon\epsilon'$ and preserves `square`. For two conjugate self-dual factors of opposite parity the first form is therefore alternating, and for equal parity symmetric. Finally `Dual a c P R` alone gives an invariant nondegenerate symmetric form for $(a,c)$, the case of the pair of labels $k,k^*$. These are positive constructions of the indicated dualities and types. They do not classify the possible labels, prove irreducibility, or assert the full decomposition.
