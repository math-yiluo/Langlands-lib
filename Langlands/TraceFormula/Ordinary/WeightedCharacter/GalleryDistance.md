# Chamber signs and additive distance

Let $i$ map a split torus $A$ into a smooth connected affine group over
a field. Take a finite set $R$ in a finite-dimensional Euclidean space
and a subspace $a$. Assign an integral cocharacter $\nu_P$ of $A$ to
each chamber $P$ in `parabolics R a`. The function assigning these
cocharacters is total on finite sets, with no condition outside the
chambers.

`GallerySigns` requires, for each relative root $\alpha$ of $i$, two
vectors whose membership in $P$ detects respectively the strict positive
and strict negative signs of $\langle\alpha,\nu_P\rangle$ for all $P$.
Write $\psi_P$ for the composite of $\nu_P$ with $i$.
`GalleryDistanceStatement` asserts the following for chambers $P,Q,S$.

* If $P\cap S\subseteq Q$, then $(\psi_P,\psi_Q,\psi_S)$ has additive
  distance. This means that the intersection of the two end radicals lies
  in the middle radical, and likewise for the opposite radicals.
* If $Q,S$ are adjacent along $v\in a$, then either this triple or
  $(\psi_P,\psi_S,\psi_Q)$ has additive distance.

This is a sufficient condition for using the dynamic composition law.
The first part translates signs into radical inclusions using
`RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots`. The second
comes from the side of the separating hyperplane occupied by $P$.
