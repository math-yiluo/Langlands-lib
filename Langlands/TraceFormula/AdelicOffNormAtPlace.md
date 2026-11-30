# Vanishing of adelic orbital integrals from one non-norm place

`Langlands.TraceFormula.adelicOrbitalIntegral_eq_zero_of_place_offNorm`
proves that a factored test has zero ordinary adelic orbital integral when
the local factor at a single place vanishes on the regular semisimple
non-norm conjugacy class there. The ambient and centralizer Haar measures
and compatible adelic quotient measure are supplied.

The proof splits off that local general linear group and identifies the
chosen coordinate using `localGLHomeomorph`. It takes a two-sided Haar
measure on the commutative local centralizer and a compatible local quotient
for the given local ambient Haar measure. The prescribed-Haar product
formula expresses the adelic integral as a product with this local orbital
integral, which vanishes by `VanishesOffNorms`.

This implements the single-place vanishing step in Arthur and Clozel,
*Simple algebras, base change, and the advanced theory of the trace formula*
(1989), Chapter 1, §4, printed pp. 43–44, with the local concordance condition
of Henniart and Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle* (2011), §I.2.5, printed p. 17.
