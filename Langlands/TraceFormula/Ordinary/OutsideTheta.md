# Logarithmic moments for the two Hecke theta tails

For the Hecke character case of the outside products in Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10), `OutsideMellin` reduces the growth estimates on two cone integrals to Gaussian moments. These moments follow from the forms of decay in `Global.Hecke.ThetaDecay`.

Write $n=[K:\mathbb Q]$ and $N$ for the mixed embedding norm. On the upper cone, $\log N\le nN^{1/n}$, so multiplying a function bounded by $C\exp(-c N^{2/n})$ by `GaussianMoment.weight` with coefficient $c/(2n^2)$ leaves a bound $C\exp(-cN^{2/n}/2)$. On the lower cone apply the same inequality to $N^{-1}$, since the weight uses the square of the logarithm.

`GaussianMoment.upper` and `GaussianMoment.lower` apply the respective integrability lemmas with these modified functions and power zero. They require the stated bound by a power of $N$ for the character and the corresponding Gaussian decay of the theta terms after removal of their constants.
