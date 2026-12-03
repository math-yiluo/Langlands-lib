# Integration over a finite block of adelic places and its complement

`adelicFiniteBlockHaar` proves `AdelicFiniteBlockHaarStatement` for a
finite set of finite places of an affine, locally finite-type group over
a number field. For any choice of Haar measures on the selected local groups,
there is a Haar measure on the complement whose product with the finite
family transports to the ambient adelic Haar measure. The integral of
a product of local functions and a complementary function therefore
factors with these measures.

`finiteFactorSplitting` is the actual topological group product separating
the selected places. Haar uniqueness in `RestrictedTensor.exists_productHaar`
absorbs the normalization scalar in the complementary measure. The
measure-preserving coordinate change and product integration give the
factorization. `insertFiniteFactors_eq_list_prod` identifies the finite
insertion with the ordered product of single-place insertions by checking
all the local projections. That formula allows the same block to be used
for pointwise matrix coefficients and norm powers.

The finite-block identity gives the measure decomposition used when
factoring the global integral in Godement–Jacquet, *Zeta Functions of
Simple Algebras* (1972), formula (13.8.1) in the proof of Corollary 13.8.
