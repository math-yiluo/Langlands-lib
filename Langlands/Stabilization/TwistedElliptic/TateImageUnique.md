# The Tate–Nakayama image of a cocharacter is unique

`tateImage_unique`: if `TateImage U ν c` and `TateImage U ν c'`, then $c=c'$.

Let the witnesses be given at finite Galois fields $E_1,E_2$ with embeddings into
$\overline F$. Let $L\subseteq\overline F$ be the compositum of their images.
It is finite Galois, a number field, and splits $U$ (base change of the
splitting over $E_1$ through the tower isomorphism). $E_i$ is an algebra over
which $L$ lies by restricting the codomain of the embedding. Choose a normalized
cocycle and idele lifts at $L$. `tateCochainEnlarge` applied to $E_1\subseteq L$
and $E_2\subseteq L$ gives $m_1,m_2$ with
$z_L=m_i^{-1}z_{E_i}\sigma(m_i)$. Both use the same cocharacter over $L$: the
extensions of $x_1,x_2$ to $L$ agree, because their extensions to $\overline F$
both equal $\nu$ (`Endoscopy.Cover.towerExtension_towerExtension`) and
extension to $\overline F$ is injective. Hence
$z_{E_2}=a^{-1}z_{E_1}\sigma(a)$ with $a=m_1m_2^{-1}$, so the two locally constant
classes agree.
