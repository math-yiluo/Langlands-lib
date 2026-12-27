# The twisted change of variable in a regular radical slice

For an automorphism $\psi$ equivariant under conjugation by a cocharacter
$\chi$, `radicalDefect` is the map $x\mapsto x^{-1}\psi(x)$ on
$U(\chi)$. The identification of the dynamic unipotent subgroup with the
first step of the weight filtration shows that $\psi$ preserves the subgroup.
The map is natural on test algebras and commutes with the cocharacter
action. `measurePreserving_radicalDefect` transfers surjectivity on
sections over the base to points over the rational coefficient algebra
using `basePointEquiv`, and applies `RadicalCoordinates.measurePreserving`.

For a standard twisted parabolic with unipotent radical $N$ and a rational
Levi element $m$, let $s$ be its quasi-semisimple part in the twisted chart.
Suppose the subgroup $\{n\in N(F):n^{-1}s\theta(n)=s\}$ is trivial.
Then `Adelic.exists_measurePreserving_radicalAction` gives a map $D$ of
$N(\mathbb A_F)$ preserving any specified Haar measure and satisfying

$$D(x)m=x^{-1}m\theta(x).$$

Indeed, `BasedAction.exists_dynamic_of_index` provides a cocharacter
cutting out the given Levi and radical such that $\theta$ commutes with
its conjugation action. Inner conjugation by $m$ also commutes with this
action, so one may take $\psi=\operatorname{Int}(m)\circ\theta$. To
check rational surjectivity, use `radicalEquiv` from `RadicalSlice`.
The centralizer coordinate of every preimage is the identity by hypothesis.
The remaining coset representative supplies the required rational point.
This argument gives a change of variables for this slice and leaves the
case of nontrivial radical centralizer open.
