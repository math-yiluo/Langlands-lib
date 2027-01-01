# Counting characters above an unmarked global datum

Fix a matrix pairing, an ambient marking, a normal section and a splitting level as in `CharacterOrbit`. Write $S$ for the image of the marking and $T$ for the image of the full marking, so $T=Z_{\widehat G}(S)$. Each local character $\chi$ determines a global datum $D_\chi$. The fibre $F_\psi$ consists of characters whose data are equivalent to $D_\psi$ after forgetting the marking. The question arises from comparing equivalence of endoscopic data and of pairs in Kottwitz–Shelstad (1999), §§2.1 and 7.1–2, with Labesse (2004), IV.3.1–2. The following count is derived for this fixed family of translated matrix data.

* `transporterCosets` is the set $R_\psi$ of cosets $xT$ for which some representative normalizes $S$ and carries some $D_\chi$ to $D_\psi$.
* `stabilizerCosets` is the subset $A_\psi$ obtained by requiring $\chi=\psi$. It contains the identity coset.

Every such representative normalizes $T$, so both sets are finite by the ambient Weyl bound. In `characterFibreEquiv`, choose a transporter $x_\chi$ normalizing $S$ for each $\chi\in F_\psi$ using `characterDatum_equivalent_iff`. Then
$$
 F_\psi\times A_\psi\longrightarrow R_\psi,\qquad (\chi,aT)\longmapsto a x_\chi T
$$
is a bijection. Right multiplication by $x_\chi$ preserves and reflects equality of cosets since it normalizes $T$. Equality of two outputs first gives equality of the characters by `character_eq_of_coset_eq`, and then equality of the second coordinates. For any transporter $b$ from $D_\chi$ to $D_\psi$ normalizing $S$, the element $b x_\chi^{-1}$ gives the required self-equivalence of $D_\psi$.

Thus `card_transporterCosets` gives $|R_\psi|=|F_\psi||A_\psi|$, and `card_characterFibre` gives the exact quotient $|R_\psi|/|A_\psi|$. The numerator counts only realized cosets. The denominator counts Weyl classes of marking-preserving self-equivalences.
