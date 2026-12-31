# Propagating a property with prescribed root signs

`GalleryPathStatement` uses the Euclidean root set $R$ and Levi space $a$ of `Langlands.GMFamily`. It records two elementary facts about chambers represented by their positive roots.

* For two chambers adjacent along $v$, a root changes sign exactly when its restriction is a nonzero real multiple of $v$. In particular roots vanishing on $a$ never change membership.
* Fix any selection of roots whose signs are to be preserved, and chambers $S,T$ agreeing on those roots. If a property of chambers holds at $S$ and propagates across every adjacent pair agreeing on those roots, then it holds at $T$.

The induction principle is a version of the gallery argument underlying `family_eq_of_protected_signs` in `GMFamilyInducedValues`, applicable to arbitrary predicates. It follows from existence of the chamber across a simple wall and the generation of positive restricted roots by simple roots. In a comparison of different crossings of a wall, one can protect a single root and propagate identities separately on its two sides.
