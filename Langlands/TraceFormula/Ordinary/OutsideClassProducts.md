# The outside coefficient on translated families of classes

`Satake.classValue` evaluates the determinant coefficient at zero after
placing the twist and radical data over the specified family of Frobenius
classes. `finiteClassValue` does this for the finite correction. Both
are extended by zero off the Levi spaces. The formulas below derive a
version of Arthur's outside construction and estimate in *A stable trace
formula I. General expansions*, §3, (3.7)–(3.9), in terms of those classes.

At a functional t suppose the central translating matrices of the twist
maps are unitary. `intertwines_translated` uses a lift x for the initial
class and $xz_t$ for the translate. On a weight space the central action
is the prescribed scalar. The identity linear map thus intertwines the
shifted action of x with the action of the translated lift at zero.
`factor_translated` gives the Euler factor identity. The shift of the
complex argument is purely imaginary, so `Products.translated` obtains
the translated partial products on the same right half-plane. Finite
order passes to the translates by `PartialL.FiniteOrder.translate`.

With one test per distinct scaled weight, assume a root set, a Levi space,
a reference chamber, positive scalings, injective signed vectors, twist
and radical data, star compatibility, a unitary initial family and finite
order for its weight products. Then `classValue_split` applies
`determinants_split` to the translated family at zero. All projections
of zero are zero. This gives the convolution of the class value for the
restriction outside T with the finite value on T minus V, whenever T
contains V.

For an inner product parameter y, `classValue_translated` and
`finiteClassValue_translated` give the original determinant coefficients
at the projected y on each quotient. If the translating matrices are
unitary throughout the quotient for L, `classValue_estimate` follows by
`distinct_estimate`. The function of the twist is real analytic and its
norm divided by $(1+\|y\|)^N$ is integrable for some natural N. The
argument requires the initial finite-order products and does not derive
them for all discrete automorphic classes.
