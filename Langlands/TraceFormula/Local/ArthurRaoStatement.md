# Polynomial coordinates for the unipotent orbit

`ArthurRaoStatement` gives a quotient measure form of the unipotent integration formula used in Arthur, *The local behaviour of weighted orbital integrals* (1988), §5, pp. 245–246, following Theorem 5.2. This is a derived statement for one nonarchimedean place. In twisted compact descent the group in the formula is the neutral Levi centralizer of the semisimple part. The finite fiber matters because the original quotient in Mœglin–Waldspurger, vol. 1, II.1.2, pp. 185–186, uses the neutral stabilizer.

Let \(J\) be connected reductive over a nonarchimedean local field \(F\) of characteristic zero. Let \(j:J\to G\) be a closed subgroup embedding in an affine group locally of finite type, with \(j(u)\) unipotent for \(u\in J(F)\). Identify \(J(F)\) by a topological group isomorphism \(e\) with a second countable locally compact Hausdorff group \(H\) with its Borel structure. Write \(C\) for the centralizer of \(e(u)\). Fix a finite-index subgroup \(Z\le C\), a two-sided Haar measure on \(H\) and compatible orbit measure data \(m\) on \(Z\backslash H\), including closedness of \(Z\).

There are a finite coordinate set \(\alpha\), an open set \(O\subset F^\alpha\), a polynomial \(D\) nonzero somewhere on \(O\), and a closed embedding \(E:F^\alpha\to J(F)\). In every matrix representation on a space with coordinates indexed by \(\mathrm{Fin}(n)\), all entries of \(E\) are polynomial in these coordinates. A measurable map \(B:F^\alpha\to H\) satisfies
\[
 B(x)^{-1}e(u)B(x)=e(E(x))\qquad(x\in O).
\]
For some additive Haar measure \(dx\) let
\[
 d\nu(x)=1_O(x)\,|D(x)|_F^{1/2}\,dx,
\]
with the residue-normalized absolute value. There are a finite measure \(\delta\) on \(H\) carried by a compact set and a positive real \(c\) such that
\[
 m.\nu=c\sum_{q\in Z\backslash C}(T_q)_*(\delta\otimes\nu),\qquad
 T_q(h,x)=Z\dot q B(x)h.
\]
Here \(\dot q\) is the representative chosen by the quotient. The sum counts each left coset once.

Arthur recalls the open parabolic orbit, polynomial density and compact subgroup average for the ordinary class. In this version one takes the exponential in weights at least two for an adapted cocharacter and uses a compactly supported normalizing function for the parabolic quotient. Relative invariance gives an invariant measure after averaging. Summing over each finite stabilizer fiber lifts that measure to the specified quotient, where uniqueness of invariant measure accounts for the scalar. The conclusion concerns the orbit measure alone and makes no assertion about convergence of the corrected weight.
