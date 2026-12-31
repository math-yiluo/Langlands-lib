# Proof of localization for the companion summands

`familyCompanionTensor` proves `FamilyCompanionTensorStatement`. It realizes
the extra occurrences from Arthur, §5.4, p. 293, (5.4.11), and Mok, §6.4,
pp. 184–185, (6.4.21)–(6.4.22), on the given summands of the negative
eigenspace. The localization uses the outside units as in Arthur, §3.5,
p. 161, before (3.5.9).

## Action on each summand

The proof constructs `unitaryModel` by the same compression argument as in
`CompanionTraceProof`. Write $N=\ker(R+1)$ and $W_\ell\subseteq N$ for a
summand. The composite projection `ontoSummand` is $P_{W_\ell}P_N$.
For $x\in W_\ell$, `intertwines` identifies the induced action on the
image of $x$ with the image of the specified summand action. Hence
`projectAction` gives $P_{W_\ell}P_N\pi(g)x=\pi_\ell(g)x$. This yields continuity
by composition. The projection carries the integrable vector function for
a test to the one on the summand and commutes with its integral. Thus the
integrated operator is precisely the double compression. Two applications
of the trace ideal property show it is trace class. The intertwining
identity also gives preservation of the inner product by restriction. The
irreducibility is part of the given decomposition. Since the test action
uses the double compression itself, the trace equality in `Models` holds
by definition. The isometric equivalence in `OnSummands` is the identity.

## Spherical support and tensor coordinates

Apply the assumed `HeckeUniformSphericalStatement` with the outside Haar
hypothesis at the connected reductive companion coordinate $e$. Its test
subgroup is trivial. This gives one finite enlargement $U$ of the
exceptional set before any choice of localization $K$.

The ordinary restriction retains every localized datum and its outside
units, so its `central` field works for all of $K$. For the other four
fields of `SphericalSupport`, split the labels according to the disjoint
sum. The ordinary cases follow directly from the restricted support, even
when an ordinary label also has coordinate $e$.

For an active companion label, triviality is the hypothesis at $e$ and
unitarity follows from `modelUnitary`. The field `K.unramified` puts $e$
in `K.U`, the set of localized data. Thus the places contain $U$ and the
outside levels agree with the spectral ones by hypothesis. Uniform
spherical action gives the required character on the fixed space. For the
support field, take any companion label over a localized datum with a
nonzero outside fixed vector. The model uses the given summand action,
so this vector satisfies exactly the assumed criterion for the label to
be active.

Finally, apply the first part of the assumed `HeckeDiscreteTensorStatement`
with the outside Haar, spherical tensor, pure tensor and spherical copy
inputs. For each choice $P$ satisfying `K.LocalProducts P`, the support
just proved gives a tensor model with compact coordinates equal to $P$.
