# Changing the reference chamber

The product over a reference chamber used to calculate (3.7) in Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45, chooses one root of each sign pair. `Chamber.reorient` extends the functions indexed by that chamber to both signs, so that one may then restrict to a different reference chamber.

`PartialL.reverse` conjugates the function across the real axis and keeps the scale. The sign of the root coordinate itself changes when the opposite root becomes the chosen representative. Thus the value of the reversed function at the negated coordinate agrees with that of `PartialL.reflect` at the original coordinate. Applying reflection again and negating the coordinate recovers the initial value.

For reference chambers $P,P'$ and a Levi subsystem, `Chamber.value_reorient` pairs each positive root of $P$ in the subsystem with the element of its sign pair that lies in $P'$. Regularity of the chambers makes the two choices inverse bijections. Membership in the chamber $Q$ of the subsystem switches precisely when the root changes sign. The resulting products agree for any odd coordinate function, at every complex argument.

`Chamber.cM_reorient` uses the unshifted and half-shifted coordinates in this identity. `Chamber.coefficient_reorient` takes the unique limits on the dense common regular set and uses continuity to conclude equality everywhere. This last step assumes finite order for the original functions. Reflection gives finite order for the reversed ones.
