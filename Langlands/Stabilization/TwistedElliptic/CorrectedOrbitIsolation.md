# Isolating rational orbits in source and target charts

`CorrectedOrbitIsolationStatement` describes a support choice for matching at the unitary identity. It is an internal application of twisted orbit separation to the endpoint maps used by the two orbital integrals.

* On every rational unitary chart there is a trial with detection and signed nonvanishing as in `CorrectedUnitaryDetection`. For any rational elliptic point, if even one endpoint of its adelic stable coset space belongs to the trial neighbourhood, that point is stably conjugate to the identity. This allows several rational conjugacy classes inside the stable class.
* On an endoscopic central form over any number field, fix a rational point $p$ equipped with orbital data. Some identity neighbourhood in its group coordinates avoids all endpoints attached to rational points with orbital data outside the geometric conjugacy class of $p$. Avoidance is the condition in `EndoscopicInterpolation`. The conclusion on this side concerns conjugacy over the algebraic closure and makes no assertion that distinct stable classes in the same geometric orbit are separated.
