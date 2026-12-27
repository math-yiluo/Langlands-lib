# Pairings on three-factor summands

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 215–216, (4.6.2), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, pp. 141–142,
(5.8.9), pair summands of the adjoint action with their duals.
`TriplePairingStatement` derives this duality for one pair of tensor
products from the pairings of their first two factors and the determinant
pairing of the third. Its inputs are `ArthurPairingStatement` and
`ArthurPowerStatement`.

For a degree $m$ and finite-dimensional complex spaces $L,R$ set
$T(L,R)=L\otimes (R\otimes \operatorname{Sym}^m(\mathbb C^2))$.
The intended factors are a centralizer space, a standard parameter space
and a power of the Arthur plane. Let $a$ pair $L$ perfectly with $L'$,
and $b$ pair $R$ perfectly with $R'$. Then `Product` gives a perfect
pairing of $T(L,R)$ with $T(L',R')$ taking the value

$$
a(x,x') b(y,y') (ps-qr)^m
$$

on $x\otimes(y\otimes(pX+qY)^m)$ and
$x'\otimes(y'\otimes(rX+sY)^m)$. All pairs of endomorphisms preserving
$a$ and $b$ preserve this pairing in the tensor action `move` with a
common element of $\mathrm{SL}_2$. In particular it is invariant for
paired representations of the two groups whenever their factor
pairings are invariant. In the self-paired case one can take the
pairing to have symmetry factor $\varepsilon\delta(-1)^m$ whenever
$a,b$ have symmetry factors $\varepsilon,\delta$, respectively.
