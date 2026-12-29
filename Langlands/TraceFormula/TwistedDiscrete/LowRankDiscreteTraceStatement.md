# Discrete trace class in low relative semisimple rank

`LowRankDiscreteTraceStatement` concerns a standard parabolic family for an affine connected reductive group $G$ locally of finite type over a number field $F$. Write $r$ for the cardinality of its finite set of simple relative roots.

* For $r\le 1$, every integrable adelic test acts by a trace-class operator on the ordinary discrete part of the canonical automorphic quotient. For every specified smooth relative dimension of $G$ there is also a `CountedDiscreteSpectrum` of the canonical action. This gives one finite list of differential directions for all compact open finite levels, with a spectral resolution and polynomial count on the discrete part at each level. The counting constants and exponents may depend on the level.
* For $r\le 2$, `ProperLeviTraceClass F G` holds. For every rational parabolic with rational Levi whose principal image in the adelic group differs from the rational subgroup of $G$, the ordinary discrete trace estimate holds on the inducing group itself.

The ordinary discrete part includes the residual spectrum. The statement imposes no extra assumptions on gradients, constant terms or counts. It makes no assertion about the ambient discrete part in rank two.

The formulation is derived from the low-rank compactness and gradient criteria in `LowRankTraceClass`, the equivalence of counting and trace class in `ResidualTraceClass`, and the strict decrease of the number of simple relative roots on proper Levis.
