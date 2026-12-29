# Adelic cocycles and their real components

Let $F$ be a number field, $A$ its adele ring and $C$ a simply connected
semisimple group over $F$. For a cocycle $\xi$ of $C_A$ on any affine
faithfully flat cover of $\operatorname{Spec} A$,
`isTrivial_of_real_of_simplyConnected` proves that triviality at every real
place implies triviality over $A$. This is the degree-one vanishing step
for comparing adelic and rational data in the setting of Labesse, *Stable
twisted trace formula: elliptic terms*, IV.2, Theorem IV.2.2, pp. 513–515.
The argument here derives it using torsors over the adele ring.

## Restriction and change of cover

`atPoint` is the base change of the cocycle along a field-valued point $b$
of the base. It uses the pullback cover and its canonical map to the original
cover, given by the counit of the map–pullback adjunction. For an affine
group on an affine base and an affine faithfully flat cover, `point_of_trivial`
uses the canonical point of the associated torsor over the cover to turn a
trivialization of `atPoint` into a point of that torsor above $b$.

Over a field and for a smooth affine group, `isTrivial_of_finiteGalois`
reduces triviality for arbitrary affine faithfully flat covers to vanishing on
finite Galois covers. The cocycle torsor is smooth and nonempty, so
`exists_finiteGalois_point_of_smooth` gives a point over a finite Galois
extension. The cocycle of that point on the new cover is trivial by the
vanishing hypothesis. Its trivialization gives a section of the torsor,
which in turn trivializes the original cocycle. Over an algebraically closed
field a finite Galois extension admits a retraction, giving
`isTrivial_of_algClosed`.

## Assembly

`isTrivial_of_real` works more generally with a smooth affine group over
$A$ with geometrically connected fibres whose base change to each finite
completion is semisimple and simply connected. At real places the assumed
trivializations give points of the torsor. At complex places use algebraic
closedness, and at finite places use `localSimplyConnectedCocycleVanishing`
on finite Galois covers, with the valuation and topology of the given
completion. The torsor inherits smoothness and geometric connectedness of
the fibres from the group. `LocallySoluble.exists_section` in
`CriterionAdelicLifting` therefore supplies a section over $A$, trivializing
$\xi$. In the case of $C_A$, geometric connectedness follows from
connectedness over $F$, and the finite fibres are simply connected by
`isSimplyConnectedFieldExtension` and compatibility of successive base changes.
