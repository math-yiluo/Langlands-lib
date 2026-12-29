# Shifting the toral part of the lift

Let $a=t_R(t)$ be the toral part of the linear image of an adelic point. Use $c,p$ as in `SpecialAmbientGeometry` and write $P$ for the diagonal image of $p$. Let $Q$ be the lifted conjugate of $P$ under $a$, and put $b=Q P^{-1}$. All the conjugations below use the target inner laws. The change from $(X,t)$ to $(c(X)b,A.t(t))$ preserves the linear image by the projection formula for $Q$ and the ambient alignment (`shift_factor`).

The proof of `shift_conj` composes conjugations by $P^{-1}$, by $a$ on the cover and by $P$. Thus if $a$ sends $U$ to $Y$ on this cover, the aligned toral point sends $U$ to $b^{-1}Y b$.

For a cocycle component $w$ with $\sigma t=r_R(w)t$, put $W=c(t_{\mathrm{sc},R}(w))$ and $d=t_{\mathrm{sc},S}(\delta_\sigma(\sigma t))$. There are two evaluations of the lifted conjugate of $P$ under $\sigma a$. First, $\sigma a=\rho_S(W)a$. Second, factor $P=(\sigma P)((\sigma P)^{-1}P)$ and use the Galois law and `lifted_delta`. Uniqueness in `shift_cocycle` gives

$$
 W Q W^{-1}=(\sigma Q)(\sigma P)^{-1}d P.
$$

Hence $(\sigma b)d(P W P^{-1})=W b$. The covering torus comparison identifies $P W P^{-1}$ with the image of $A.b(w)$, so both factors following $\sigma b$ commute. This gives `shift_equation`. Applying $c$ to the original lift equation and using `shift_conj` and `shift_equation` proves `shift_lift` with the corrected cochain $A.b(w)\delta_\sigma(\sigma t)$.
