# Rational points and split finite-place cutoffs

`cyclicRationalNormOnePoint` takes an upper rational matrix to the principal
norm-one point of the Weil restriction. Its finite components are the
coefficient localizations by `localPointsEquiv_atPlace_rational`.
For the adelic coordinate, `mem_rationalNormOneSubgroup_weil_iff` supplies a
rational representative. Comparing at one upper finite completion with
`finiteComponent_cyclicWeilAdelicMap` and `finiteTensorMap_one_tmul`
determines each rational entry by injectivity of the completion map.
`exists_cyclicRationalNormOnePoint_mem_three_finite_places` sends three open
sets through the local point charts and applies weak approximation in the
completed tensor matrix groups.

At a split place the ordered product in cyclic matrix coordinates transfers
regular ellipticity by `isSigmaElliptic_of_splitLocalization`.
`orderedProduct_twistedConj` gives ordinary conjugacy of the ordered products
of locally twisted-conjugate tuples.

`exists_splitWeilOrbitTest` pulls back the indicator of the compact open
coordinate box furnished by `exists_splitLocalizationOrbitCutoff`. It takes
value one at the chosen rational point and is supported in the prescribed
coordinate neighborhood. The test and each of its upper-place factors take
only the values zero and one. The split upper-place test comparison expresses
the indicator as a tensor on the upper completions; each upper factor is a
coordinate indicator composed with a map, which gives its binarity. Nonzero evaluation at
a local twisted conjugate of a listed matrix forces its rational twisted
class to equal the chosen class.

The construction supplies the rational choice and the split-place cutoff
used in the global density argument of Arthur–Clozel (1989), Chapter 1,
Proposition 2.7, printed pp. 15–16.
