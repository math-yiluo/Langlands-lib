# The ordinary coefficient at a matched endoscopic occurrence

`Langlands.Stabilization.StandardModel.SiteWeightStatement` derives the ordinary coefficient needed for the comparison of endoscopic terms in Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 191–196, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 123–127. It uses the ordinary specialization of the global coefficient in Arthur (3.2.4).

Take a realized representative $E$ of an elliptic relevant class $c$ in an ordinary global setting. `SiteWeight.Cyclic` says that the identity on each of the two centre character modules is a finite sum of equivariant maps factoring through finitely generated modules with smooth cyclic image of Galois. The factors may use different cyclic extensions. `SiteWeight.Matched D E` asks for an isomorphism of the ambient dual groups identifying the endoscopic dual subgroups, extension conjugacy and action of the datum elements as in `DatumTransport.Compatible`. It concerns only the indices entering the coefficient.

Given `DatumTransportStatement`, `HeckeKernelsStatement` and `KerOneStatement`, the cyclic hypothesis implies $k(E)=1$. For every matched ordinary datum $D$, the class coefficient in $\mathbb C$ is then

$$\iota(c)=\operatorname{barredCentreOrder}(D)^{-1}\,|\operatorname{Out}(D)|^{-1}.$$

This allows an occurrence in the parameter expansion to use its own matrix and extension model while the Hecke class retains the global coordinates used for the localization kernels.
