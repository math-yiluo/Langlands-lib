# Outside classes on the support of a split torus test

Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2,
uses outside classes attached to discrete contributions. This module derives
the attachment and the resulting estimates for the split torus of
`OutsideSplitSelection`. It takes a `DiscreteComponent` for the torus as input.

First, `DiscreteData.regular_noncentral` applies to any group in the discrete
construction. A central representative acts by the identity on Levi heights
by uniqueness of the height action. The quotient by the ambient height space
has positive dimension by properness, so the determinant of the difference
from the identity vanishes. This contradicts regularity. Thus for commutative
adelic points the sum over proper Levi pairs is empty and `aDisc_of_comm`
reduces the discrete coefficient to the main term.

For the split torus the adelic coordinate proves commutativity. Every class in
`D.support t` has a nonzero discrete coefficient, so `occurs_main` puts it in
the image of the main discrete realization. Locally inversion is a continuous
group automorphism preserving the compact open level and hence Haar measure.
The Gelfand trick in the Hecke corner gives `sphericalOff` for every finite
set of places.

`SelectedParameter D π q` means that π has a label formed from an
infinitesimal character and an away Hecke character realized by the family q.
For a test at a level matching the standard levels outside V, a nonzero
character value on a class in the support supplies such a label by
`DiscreteComponent.label_of_nonzero`. The family of the discrete Hecke
character realizes the label. By `discreteFamily_iff` every realization of
any such label on the same class is that family. This proves
`existsUnique_of_test`.

For selected parameters on the support, `estimate_of_support` gives real
analyticity and integrability after division by a power of one plus the norm
on the orthogonal quotient. `restrict_of_support` identifies the independently
selected family for a larger set T with restriction from V. Substitution into
`selected_split` gives `split_of_support`, the splitting formula with finite
factor at T ∖ V. The estimate is for each individual class and makes no
uniform assertion over the discrete spectrum.
