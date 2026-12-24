# Schwartz restriction to the real norm-one subgroup

`Arch.splitSchwartz` proves `Arch.SplitSchwartzStatement` from `ArchNormOne`.
For a real reductive group $G$ of inner type, write $g=a(g)\pi(g)$ with
$a(g)$ in the split central component and $\pi(g)$ in the norm-one group
$M={}^0G$. Fix a continuous circle character $\zeta$ of the split component
and Iwasawa data $d$ on $M$.

The proof takes `Split.restrictSchwartz` from `ArchSplitSchwartz` as the
continuous complex linear equivalence. Its two evaluation lemmas,
`Split.restrictSchwartz_apply` and `Split.restrictSchwartz_symm_apply`, give
both required identities
\[
   (e f)(m)=f(m), \qquad
   (e^{-1}\varphi)(g)=\zeta(a(g))^{-1}\varphi(\pi(g)).
\]
The spherical function and Cartan length on $M$ enter both spaces, pulled
back along $\pi$ on $G$. In the construction of the equivalence,
restriction bounds each seminorm by the ambient seminorm with the same
exponent and the Lie directions included from $M$. For extension, unitarity
controls the undifferentiated bound. The product rule then expresses each
successive derivative using a scalar character derivative and the projected
Lie direction. These estimates give continuity in both directions.
