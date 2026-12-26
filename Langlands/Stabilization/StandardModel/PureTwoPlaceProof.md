# Proof of the simultaneous factorization with a selected place

The theorem `pureTwoPlace` proves `PureTwoPlaceStatement` of the module
`Langlands.Stabilization.StandardModel.PureTwoPlace`. The private lemmas
in the namespace `PurePlaces` are stated for an arbitrary index $m$ of
the complementary enumeration; the theorem applies them to the index
$m = \mathrm{inl}(\mathrm{inr}(j))$ of the selected archimedean place.
Write $q = U.\mathrm{loc}(m)$. The joint group `JointGroup` is the
subgroup of adelic points with trivial coordinates at $p$ and at $q$.

## A joint form away from both places

1. `omitFactor` replaces the local function at $m$ by the constant one
   and keeps the factors `factor` of the source test at all other
   indices. `jointProduct` is the product in the sense of `finprod` of
   this family, evaluated at the coordinates of a point of the joint
   group.
2. `insert_away` realizes a finite tuple in the joint group. Given a
   finite set $t$ of indices and local points $x$, transport the points
   at the indices of $t$ with $m$ erased to their places by `loc`
   (through `Function.extend` and injectivity of `loc`) and apply
   `finiteSetInsertion`. The result has coordinate $x_i$ at each index
   $i\in t\setminus\{m\}$ and the identity at every index outside $t$.
   It is trivial at $p$ by `away` and at $q$ by injectivity, so it lies
   in the joint group.
3. `simultaneous_away` evaluates all tests whose windows lie in $t$ at
   this one point. At an index outside $t$ the coordinate is the identity.
   Such an index lies outside the window, so it is an extra place where
   the source test is basic by `offSource`. By `D.Inputs` the basic
   function is the indicator of a subgroup and has value one at the
   identity. The finite product therefore reduces to the product over
   $t$ of `omitFactor` at $x$.
4. `LocalForms.basic_values` shows that both functionals of every
   component take the basic function at every extra place to one. For a
   component in the image of `index` this follows from the realization
   `remaining` and the conditions `unitOp`, `fundamental` and
   `unitStable` of `D.Inputs`. For any other component it is the
   normalization `omitted` of `LocalForms`.
5. `joint_extension` takes a family $l$ of local functionals with these
   basic values. It replaces the functional at $m$ by evaluation at the
   identity, which takes the constant one to one. It then applies
   `RestrictedProductFormsStatement` to the functions `jointProduct` on
   the joint group, with windows `window` and the evaluation hypothesis
   of step 3. The resulting linear form $C$ satisfies
   $$C(\mathrm{jointProduct}(z)) = \prod_{i\in \mathrm{window}(z)\setminus\{m\}} l_i(\mathrm{factor}_i(z))$$
   for every simultaneous test $z$, since the factor at $m$ is one.

## Restoring the selected place

6. `isolate` inserts a point $y$ at $q$ into a point $b$ of the joint
   group and projects away from $p$ with `awayPart`. The coordinate at
   $q$ is $y$, and the coordinate at every other index is the one of $b$.
   Admissibility (`restricted`) gives finite multiplicative support.
   Adjoining $m$ to the support and computing both products over this
   finite set shows that the complementary source test at this point is
   $\mathrm{factor}_m(y)$ times `jointProduct` at $b$.
7. `restore` computes `awayAux` of the `TwoPlaceForms` with components
   $a$, $l_m$ and $C$ on the complementary test. By step 6, the function
   of $y$ to which $l_m$ is applied is `jointProduct` at $b$ times
   $\mathrm{factor}_m$. Linearity of $l_m$ and then of $C$ pulls out the
   two scalars, and since $m$ lies in the window the result is the
   product of $l_i(\mathrm{factor}_i)$ over the entire window. No local
   value is divided by.

## The theorem

`PureComponentFormsStatement` gives the first conjunct `Evaluates` and
forms $Y$ satisfying `Identities`, `Products` and `PureTerms`. For every
component, `joint_extension` is applied separately to the operator
functionals and to the transfer functionals of `rest`; the two forms are
the pair `C`. The forms $X$ are the restrictions `atAux` of the given
functionals at $p$ and the contractions `awayAux` of `operatorForms` and
`endoscopicForms`, with the given geometric data. Then `Separated` holds
by definition, the local part of `Products` holds by definition of
`atAux`, and its complementary part is step 7. `ComponentFormsStatement`
supplies `X.Identities`.

`LocalForms.compare_tests` proves `PureTerms` for $X$ from that for $Y$.
The test `test` is a product at $p$ of a local test and a complementary
test. By `Factorizes`, part of `Identities`, each global term of $X$ and
of $Y$ is the product of its local and complementary factors at these
tests. By `Products` these factors agree for $X$ and $Y$. The witness
$z'$ supplied for $Y$ therefore serves for $X$. This compares the two
families of forms on the simultaneous tests only.
