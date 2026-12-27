# The invariant pairing on the Arthur plane powers

The duality of the tensor summands in Arthur, *The Endoscopic
Classification of Representations*, §4.6, pp. 215–216, (4.6.2) and the
argument leading to (4.6.4), uses the self-duality of the irreducible
plane factors. See also Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, pp. 141–142,
(5.8.9) and its proof. `ArthurPairingStatement` gives the pairing,
including its normalization, in the coordinates of `ArthurPower`.

Assume `ArthurPowerStatement`. For every nonnegative integer $m$, the
complex plane power of degree $m$ admits a perfect bilinear pairing $b$
with

$$
b((pX+qY)^m,(rX+sY)^m)=(ps-qr)^m.
$$

It is invariant under the simultaneous action of $\mathrm{SL}_2$ and
satisfies $b(y,x)=(-1)^m b(x,y)$. Thus it is symmetric in odd dimension
$m+1$ and alternating in even dimension. For $m=0$ the value on two
pure powers is $1$.
