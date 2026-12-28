# A duality involution on constituent indices

In Arthur, *The Endoscopic Classification of Representations*, §4.6,
Lemma 4.6.1, p. 215, (4.6.2), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, Lemma 5.8.1,
pp. 141–142, (5.8.9), a single involution on the index set matches the
summands to their duals. `SummandInvolutionStatement` isolates the choice
needed when decomposing the individual blocks. For instance, a splitting
of a multiplicity space determines its own index set, and the splittings
of two partner spaces must be chosen together.

Let $d$ be an involution of $I$. For $i\in I$, a choice $a\in F_i$ has
index set $K_i(a)$. The relation $R_{ij}(a,b;k,l)$ specifies compatibility
of constituents in two choices. The condition $T_i(a;k)$ records an extra
requirement such as a symmetry sign at a fixed constituent. Assume the
following local existence statements.

* If $d i=i$, some $a$ admits `Within`. There is an involution $r$ of
  $K_i(a)$ with $R_{ii}(a,a;k,rk)$ for every $k$ and $T_i(a;k)$ when
  $rk=k$.
* If $d i=j$ and $i\ne j$, some $a,b$ admit `Across`. There is a
  bijection $e:K_i(a)\to K_j(b)$ with both $R_{ij}(a,b;k,e k)$ and
  $R_{ji}(b,a;e k,k)$ for every $k$.

Then there are simultaneous choices $f_i\in F_i$ and an involution $D$
on `Total`, the disjoint union $\coprod_i K_i(f_i)$. The conclusion
`Lifts` says that $D(i,k)=(d i,l)$ for some $l$ satisfying
$R_{i,d i}(f_i,f_{d i};k,l)$, and that $T_i(f_i;k)$ holds for each fixed
point of $D$. No finiteness or prescribed order on $I$ is required.
