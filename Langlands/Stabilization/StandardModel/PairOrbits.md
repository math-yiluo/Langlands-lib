# Simultaneous conjugacy and the joint centralizer

These constructions keep track of the orbits in Arthur, *Unipotent
Automorphic Representations: Global Motivation*, §8, Lemma 8.3, p. 59.
Write $H=G^0$. For a first coordinate $s$, `sectionAt G s u` consists
of the elements of $Hu$ commuting with $s$. This is a union of components
of $K_s=C_G(s)$ because $K_s^0\subseteq H$. Conjugation by $H$ preserves
$Hu$ and transports ellipticity in the full centralizers by the induced
isomorphism on the centers of the connected joint centralizers.

`label G s t` is the simultaneous $H$-conjugacy class of $(s,t)$, recorded
as a set of pairs. For fixed $s$, equality of labels is exactly conjugacy
of the second coordinates by $C_H(s)$. The operation `flip` interchanges
the coordinates of a label and is involutive.

The stabilizer `joint G s t` is $C_H(s)\cap C_H(t)$. Its component order
and the recursive constant on its identity component are invariant under
simultaneous conjugation by `OrbitCount.term_conj`. Thus `value_label`
computes the weight of an orbit using any pair in it. The auxiliary
function `value` uses zero for the empty set.
