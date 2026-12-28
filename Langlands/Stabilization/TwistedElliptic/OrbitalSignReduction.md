# Reduction of the orbital sign statement to its local and global inputs

The theorem `orbitalSignReduction` proves
[`OrbitalSignReductionStatement`](OrbitalSignReductionStatement.md).
Its explicit form `orbitalSignStatement_of_inputs` takes four hypotheses and deduces
[`OrbitalSignStatement`](OrbitalSign.md), the existence, invariance and rational
reciprocity of the orbital sign in Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §V.2, pp. 524–525.

## The inputs

- [`KottwitzSignProductFormulaStatement`](../../GroupScheme/KottwitzSignProductFormulaStatement.md)
  gives finite support of the nontrivial rank signs and product `1` for the finite and real
  signs of a connected reductive group over a number field.
- [`NeutralReductiveStatement`](NeutralReductiveStatement.md) asserts that in characteristic
  zero the neutral component of the twisted centralizer of a quasi-semisimple point is connected
  reductive (Kottwitz–Shelstad 1999, Theorem 1.1.A(1), and Steinberg 1968).
- [`QuasiSplitInnerFormModelUniqueStatement`](../../GroupScheme/Rational/QuasiSplitInnerFormModelUniqueStatement.md)
  identifies the quasi-split models of isomorphic connected reductive groups over a field up
  to isomorphism (Conrad 2014, Proposition 7.2.12).
- [`AdelicEndpointLocalStatement`](AdelicEndpointLocalStatement.md) gives local
  quasi-semisimplicity and compares the neutral components at `p`, at endpoints of stable
  adelic cosets and at endpoints of their right translates.

The module also uses the Library's proved results `quasiSplitInnerFormExistence` (every
connected reductive group over a field has a quasi-split inner form), `splitRank_eq_of_iso`, and
`killingPositiveIndex_eq_of_iso` and `killingPositiveIndex_baseChangeField` (module
`Langlands.GroupScheme.KillingPositiveIndexTransport`).

## Local lemmas (namespace `OrbitalSign`)

Over a field `K` of characteristic zero, the local sign predicates are `HasFiniteSign` and
`HasRealSign`.

- `HasFiniteSign.eq_of_iso` and `HasRealSign.eq_of_iso` show that two local signs agree when the neutral
  components they are computed from are isomorphic. The quasi-split models chosen in the two
  signs are isomorphic by `QuasiSplitInnerFormModelUniqueStatement`, and split rank and positive
  Killing index are invariant under isomorphism.
- `HasFiniteSign.eq_kottwitzRankSign` identifies a finite-place sign with `kottwitzRankSign q` for any
  quasi-split presentation `q` of a connected reductive group isomorphic to the neutral
  component.
- `HasRealSign.eq_kottwitzRealSign` identifies a real-place sign with `kottwitzRealSign N K φ q` when the
  base change `N_K` of a group `N` is isomorphic to the neutral component. This uses
  `killingPositiveIndex_baseChangeField` to compare the index of `N` read through `K` with that
  of `N_K`.
- `exists_hasFiniteSign` and `exists_hasRealSign` give a local sign for a quasi-semisimple point.
  Its neutral component is connected reductive by `NeutralReductiveStatement`, and
  `quasiSplitInnerFormExistence` gives a quasi-split presentation.

Over a number field `F`, the local results combine to give three lemmas for adelic points.

- `hasSign_eq_of_neutralIso` proves that signs of `δ` and `δ'` agree if the neutral components
  at `δ` and `δ'` are isomorphic at every finite and real place. Indeed the two families of
  local signs agree place by place, so they give the same product.
- `hasSign_unique` applies this comparison with `δ' = δ`.
- `exists_hasSign` constructs a sign of a locally quasi-semisimple adelic point provided every
  family of finite-place signs for it is trivial outside a finite set.

## The main proof

Fix `F`, `G`, `θ` and `p` with `p θ` quasi-semisimple, and let `I` be the neutral component of
the twisted centralizer of `p θ`. It is connected reductive by `NeutralReductiveStatement`. At
each finite place and each real place choose a quasi-split presentation of `I_{F_v}` with
`quasiSplitInnerFormExistence`. Kottwitz's product formula for `I` gives that the rank signs are
almost all trivial and that the product of all local signs is `1`.

By `AdelicEndpointLocalStatement`, `p_v θ_v` is quasi-semisimple and `I_{F_v}` is isomorphic to
the neutral component at `p_v`. So every local sign of `p` exists and equals the corresponding
Kottwitz sign of `I` (`HasFiniteSign.eq_kottwitzRankSign`, `HasRealSign.eq_kottwitzRealSign`).
Hence `HasSign θ (adelicPoint p) 1`, which is rational reciprocity, and with `hasSign_unique`
the sign of `p` exists and is unique.

For an endpoint `δ` of an adelic coset `c`, `AdelicEndpointLocalStatement` gives local
quasi-semisimplicity and isomorphism of the neutral components with those at `p` outside a
finite set `S`. Outside the union of `S` and the finite set where Kottwitz's rank sign of `I` is
nontrivial, every finite-place sign of `δ` equals that of `p` (`HasFiniteSign.eq_of_iso`) and so
is `1`. Thus `exists_hasSign` gives existence for every endpoint and `hasSign_unique` gives
uniqueness. Apply existence both at `δ` and at the endpoint `δ'` of a right translate `c'`
of `c` to obtain `HasSign` for their chosen values via `value_spec`. The neutral components
at `δ` and `δ'` are isomorphic at every finite and real place, so `hasSign_eq_of_neutralIso`
gives `value θ δ = value θ δ'`.

The two completion instances `CharZero (FiniteCompletion F v)` and `CharZero w.Completion` are
declared as local instances, derived from the injectivity of `F → F_v`.
