# A positive character expansion for the exceptional correction

`ExceptionalExpansionStatement` constructs the positive presentation used
in `ExceptionalFamiliesStatement`. The sources are Arthur, *The Endoscopic
Classification of Representations*, pp. 210–211, (4.5.14)–(4.5.15), and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, pp. 136–137, (5.7.20)–(5.7.22). The construction uses the
involutions of the proper Levi induction before the global intertwining
identity has been deduced.

Start with a bounded presentation `E` of the ordinary discrete traces on
`Q`. Take a proper Levi packet `P`, induced actions with commuting
involutions `T i`, and irreducible Hilbert sum decompositions `B i` of
their negative spaces. At the selected datum $e$ assume the two packet
expansions of `ExceptionalLevi` on the actual member of `E.families`.
For each Hecke bound, `Active` requires that only finitely many packet
members have a nonzero operator anywhere on that bound. For each member,
`FamilyCompanion.FiniteRange` requires that the images on that bound lie
in a common finite-dimensional subspace.

For a positive rational correction coefficient $c$, the conclusion
constructs `FamilyCompanion.Models` for every negative-space decomposition.
The corresponding `ExceptionalExpansion.expansion` presents the ordinary
pieces and the extra piece `ExceptionalFamilies.correction Q c`. It keeps
the same equivalence of families, volumes and original terms. The new
indices are pairs of a packet member and an irreducible occurrence in
its negative space. Each has coefficient
$\operatorname{scale}(P,c,i)/4$, with the scale of `ExceptionalLevi`.
This is a nonnegative expansion, bounded uniformly on Hecke bounds and
of finite evaluated support at each individual family.

`ExceptionalLeviStatement` gives the multiplicity-weighted sum.
`CompanionTraceStatement` with `HilbertSumTraceStatement` supplies the
compression formula on each negative space. Existence of the packet and
decompositions, the two admissibility inputs and the orbit blocks for
separating the resulting characters are separate from this construction.
