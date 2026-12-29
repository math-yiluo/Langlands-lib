# The ordinary family from the group

This construction specializes the proper Levi geometry to the ordinary term in Arthur, *The invariant trace formula II. Global theory*, §4, pp. 516–517, (4.3)–(4.4). It uses the rational conjugacy class convention of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1. The radius is the norm of the imaginary part of the infinitesimal character as in Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40.

Let $G$ be a connected reductive group over a number field $F$. Fix a smooth dimension for $G$, Euclidean coordinates on the real dual of its rational character lattice and a Cartan frame at infinity. `DiscreteData.ofGroup` constructs the `DiscreteData` with these choices. `ofGroup_coordinates`, `ofGroup_frame` and `ofGroup_atRadius` identify the coordinates, frame and radius set by definition.

`groupInduction` uses `inducingSources` to choose one Iwasawa compact and a closed linear representation. It uses the specified smooth model, with the differential commutator theorem `adelicDifferentialCommutator_of_smooth`. Since `HasCommonIwasawa` only uses the compact, `groupInduction_common` follows immediately. `geometricFamily`, `leviHeightAction`, `leviWeylCount` and `properFiniteness` give the hypotheses of `properRealization_of`. Applying `DiscreteData.realize` to its conclusion builds the finite proper Levi family for the identity twist. `DiscreteData.terms` then uses `realizedStandardTerms` for the actual operators.

For any `DiscreteData`, `orbitWeight` is the number of semistandard conjugates times the weight per semistandard Levi. For a regular rational Weyl class with representative $s$ this is

$$
 \#\operatorname{Orb}(M)\,\frac{|W_0^M|}{|W_0^G|}
 \left|\det(s-1\mid\mathfrak a_M/\mathfrak a_G)\right|^{-1}.
$$

`weight_eq_orbitWeight` applies `properCoefficient` to the quotient representative and uses `leviWeylCount`. Thus the displayed scalar equals the inverse-normalizer weight of the class. `aDisc_orbitWeight` and `trace_orbitWeight` substitute this equality in the finite sums of `DiscreteData.aDisc_eq` and `DiscreteData.trace_eq`. In both identities the separate $M=G$ term has weight one. These are identities of the defined coefficients and trace expressions. Trace class for the Hecke lifts is addressed in `DiscreteConvergence`.
