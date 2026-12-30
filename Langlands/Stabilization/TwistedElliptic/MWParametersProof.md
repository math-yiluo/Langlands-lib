# Construction and conjugacy of twisted semisimple parameters

`mwParameters` proves `MWParametersStatement`, the frame construction and assertions (3)–(4) of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1, pp. 749–751.

`MW.Splitting.frame` obtains the torus, rational Borel and fixed normalizer lifts from a preserved pinning. For an arbitrary frame, `MW.Local.geometry` identifies the induced Borels and proves existence and rigidity of the correction by the connected centralizer. Transport by a torus point between two lifts of the same coinvariant then gives equality of their local Weyl subgroups by `MW.Frame.Geometry.local_eq`.

For each twisted inner form, `MW.Raw.unique_positive` corrects the cocycle pointwise. Uniqueness of the aligned element in a local coset makes the corrected function a cocycle and gives uniqueness of the positive representative. The same uniqueness applied to the two paths around the intertwining square gives `MW.Raw.criteria`, identifying ordinary conjugacy, based conjugacy and conjugacy modulo local Weyl corrections. The argument concerns the parameter space of VII.1.1. The association to rational semisimple elements belongs to VII.1.2.
