# The weighted trace for an isolated rational orbit

`generalLinearWeightedSingleOrbitTrace` specializes
`generalLinearSimpleWeightedTraceFormula` to a test whose geometric support
isolates a rational conjugacy class. The rational conjugacy transport of the
centralizer measures is the one used by `SingleOrbitSimpleTrace`. The
weight is trivial on rational points, so this transport also intertwines
weighted orbit functions.

With the character trivial on the distinguished centralizer, the terms from
the class are positive measure scalars times its weighted orbital integral.
Terms outside the class vanish by orbit isolation, and the geometric
representatives cover the distinguished class when its orbital integral is
nonzero. Thus the sum has a nonzero coefficient multiplying that integral and
the trace is nonzero.
