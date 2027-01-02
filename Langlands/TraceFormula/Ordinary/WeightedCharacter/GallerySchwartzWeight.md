# Weighted trace of a central Schwartz test in a gallery

`GallerySchwartzWeightStatement` uses the nonarchimedean data of `GallerySchwartzStatement` together with a gallery compact, a split component of the Levi, an arrangement in real coordinates for the imaginary parameter space, and normalized pairs from a base chamber $P$. Write $N_S$ for the resulting unitary operators. Fix $x$ in the directions preserving the central character $\zeta$. Give the central Schwartz space the spherical function and central quotient height of `GallerySchwartzStatement`.

The integrated operator $I(f)$ on the completed compact model is a continuous linear function of $f$, uniquely determined by agreement on compact lifts. Its entries on compact open fixed spaces are absolutely convergent quotient integrals of $f$ times the corresponding matrix coefficients. Both $I(f)$ and the weighted operator $W(f)$ are trace class. The regular weighted sum of
$$
  N_S(x)^{-1} N_S(x+d) I(f)
$$
converges in operator norm to $W(f)$ as $d$ tends to zero. The operator $W$ and its trace $\Theta$ are continuous linear functions of $f$. When $a$ is the central space, $W=I$. For a compact lift, $\Theta(f)$ agrees with the normalized weighted trace formed using the lift at $x$.

To identify the canonical normalization, **keep $I(f)$ fixed** and let $y$ vary over the full parameter space. Write $w(y)$ for the scalar weight of the trace family with $x$ replaced by $y$ in the displayed shifts. Then $w$ is real analytic, and $\Theta(f)=w(x)$. On the dense open common regular locus, $w(y)$ is the weight of the trace using the raw intertwining ratio at $y,y+d$, multiplied by $m_S(y+d/2)/m_S(y)$ for the full chamber weight $m_S$. This prescription uniquely determines $w$ among continuous functions, including at singular $x$. No analyticity of the Schwartz test operator in its own parameter is asserted.

The half shift follows Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, (2.4). This specialization uses `SchwartzOperatorStatement` for the test, `SchwartzWeightStatement` for continuity of the weighted sum and `GallerySmoothStatement` for the half-shift comparison with fixed test operator. The normalized pairs already use the square root of the full weight, so the normalized sum takes no further rank-one corrections.
