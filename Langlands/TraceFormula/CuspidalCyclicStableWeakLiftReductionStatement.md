# Reduction of the σ-stable weak lift to one place at a time (statement)

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReductionStatement`, namespace
`Langlands.TraceFormula`. This statement module contains no proof. It defines one
proposition, with universe parameters `u uV uW`:

- `CuspidalCyclicStableWeakLiftReductionStatement`, the implication

  `Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uW} →
    CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW} →
      CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`.

## The three propositions

- **`CuspidalEulerConstituentRecoveryStatement.{u, uW}`** (module
  `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement`). Fix a number field
  `F : Type u` with compact adele quotient. Take two finite lists of positive-rank cuspidal
  classes, each class with a spectral system realized by a presentation in universe `uW`.
  Suppose their finite sums have the same normalized local Euler polynomials at almost all
  places. Then the lists agree up to a permutation.
  - The universe `uW` is that of the presentations of the lift in the other two propositions.
  - The field `F` is the field `L` of the lift.
- **`CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}`** (module
  `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceStatement`). Under the hypotheses
  of the σ-stable weak lift, for every finite place `v` of `K` there is a lift with the global
  properties. It also has the local properties at the one place `v`: the spherical spectra at
  the places above `v` if `v` is unramified and outside the exceptional set of `D`, and the
  local isomorphisms if `v` splits.
- **`CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`** (module
  `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`). Under the same hypotheses
  there is one lift with the global properties and with the local properties at every place.
  At the unramified places outside the exceptional set of `D`, the places above lie outside
  the exceptional set of the lift's presentation, with the residue-degree Satake parameters
  as its eigenvalues there.

## Why the implication holds

The implication rests on strong multiplicity one: a cuspidal representation of `GL_{r+1}` over
`L` is determined by its Hecke eigenvalues at almost all places. Assume the hypotheses of
`CuspidalCyclicStableWeakLiftStatement`.

1. **Lifts for each place.** For every finite place `v` of `K`,
   `CuspidalCyclicStableWeakLiftAtPlaceStatement` gives a lift `T_v` with presentation
   `P_v : CuspidalSpectralPresentation.{u, uW} T_v`.
2. **One cuspidal class.** By clause 2 of that statement, each `P_v` is an arithmetic weak
   base change of the presentation `D`. So for any two places `v` and `v'`, the spectral
   systems of `P_v` and `P_{v'}` agree at almost all places of `L`: at each such place both
   are the Satake parameters of `D` at the place below, raised to the residue degree. Their
   normalized Euler polynomials therefore agree at almost all places. The class of `T_v`, as a
   positive-rank cuspidal class over `L`, has the spectral system of `P_v` in the universe
   `uW`, and likewise for `v'`. `CuspidalEulerConstituentRecoveryStatement`, applied to a list
   of one class on each side, gives `T_v.isoClass = T_{v'}.isoClass`.
3. **Equal local components.** Two presentations of one cuspidal class have equivalent
   irreducible local components at every finite place. For two presentations of the same
   realization this is `CuspidalSpectralPresentation.nonempty_localComponent_equiv` (module
   `Langlands.Automorphic.AssociatedPresentationComparison`); the components are irreducible
   by clause 5. For presentations of two realizations with the same class, first transport one
   presentation along an equivalence of the realizations
   (`CuspidalSpectralPresentation.transport`). Fix one of the lifts, `T` with presentation `P`. At every finite place `v` of `K`, the local
   components of `P` above `v` are then equivalent to those of `P_v`. Where clause 3 of the
   at-place statement applies at `v`, they have the residue-degree spherical spectra. Where
   clause 4 applies at `v`, they are equivalent to `π_v` through `K_v → L_w`. This includes
   `v = v₁` and `v = v₂`.
4. **One presentation with every property.** Clause 3 of `CuspidalCyclicStableWeakLiftStatement`
   asks more than a spherical spectrum: the places above `v` must lie outside the exceptional
   set of the presentation, with the residue-degree Satake parameters as its own eigenvalues
   there. Where clause 3 of the at-place statement applies, the integral fixed space of each
   local component of `P` above `v` is nonzero. Only finitely many of these places lie in the
   exceptional set of `P`. At those places, choose spherical reference vectors in these fixed
   spaces, keeping the local factors of `P`. This gives a presentation of `T` whose exceptional
   set excludes all places above such `v`, with the residue-degree Satake parameters as its
   eigenvalues there. Its other properties are unchanged: clauses 1 and 6 concern the class
   of `T`; clause 2 holds at almost all places; clauses 4, 5 and 7 concern local components up
   to equivalence. So clause 4 holds at every split place `v`, from `P_v` through step 3, and
   clauses 1, 2, 5, 6 and 7 hold as for every `P_v`.

This module states the implication and does not prove it.

## Provenance

This is derived content. The implication is the passage from comparisons of trace formulas to
one cuspidal representation with all the local properties. Each comparison determines a
cuspidal representation over `L` by its Hecke eigenvalues outside a finite set of places. The
passage is in J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula*, Annals of Mathematics Studies 120 (1989), registered literature ID
`arthur-clozel-1989-base-change`:

- Chapter 1, §6.3 (printed pp. 54–56), where the twisted side of (6.2) is "the unique cuspidal
  representation" determined by the Hecke eigenvalues;
- Chapter III, §4 (printed pp. 202–212).

The uniqueness is strong multiplicity one. It is used in the form of H. Jacquet and
J. A. Shalika, *On Euler Products and the Classification of Automorphic Forms II*, Amer. J.
Math. 103 (1981), 777–815, Theorem 4.4 (printed p. 809; registered literature ID
`jacquet-shalika-1981-euler-ii`). For two representations induced from cuspidal ones whose
unramified components agree outside a finite set of places, that theorem shows that their
cuspidal data are associate. For one cuspidal representation on each side, this is strong
multiplicity one. Arthur–Clozel recall the theorem as (2.4) of Chapter III, §2 (printed
p. 200), and use it in the weak lifting argument of Chapter III, §4 (printed p. 204).

`CuspidalEulerConstituentRecoveryStatement` is the numerical step of that theorem, in
Euler-polynomial form, for lists of cuspidal classes. Here it is used for lists of one class.
