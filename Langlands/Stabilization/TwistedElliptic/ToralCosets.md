# Extending a neutralization over cosets

`extendNeutralization` is an elementary group calculation for a restriction map $r:H\to G$. The automorphism $U_g$ and factor $D_{g,h}$ are the data at the identity projection. The families $B_{g,h},V_{g,h,l}$ give their analogues at projection $g$. The compatibility identities express associativity of the products
$$
P_{g,h}(x,y)=x U_g(y)D_{g,h}
$$
in the form $P_{g,h l}(x,y B_{g,h}(z)V_{g,h,l})=P_{g h,l}(P_{g,h}(x,y),z)$.

Write $g=r(s_g)t_g$ with $t_g$ constant on right cosets of the image. Given a solution $a$ on $H$ constant on fibers of $r$, set $b_g=a_{s_g}D_{r(s_g),t_g}$. Applying associativity with $z=1$ gives $P_{r(\sigma),g}(a_\sigma,\sigma b_g)=b_{r(\sigma)g}$. Solve $P_{g,h}(b_g,k_{g,h})=b_{g h}$ uniquely for $k_{g,h}$. Associativity now proves both equivariance under $H$ and the neutralization identity at every projection. The explicit formulas preserve membership in any subgroup containing $a,D$ and preserved by the inverse automorphisms $U_g^{-1}$. This is the integral condition in the torus application.
