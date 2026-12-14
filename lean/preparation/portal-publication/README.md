# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal quasisymmetric power-sum coefficients and symmetry

## Original statement

    Let $f\in\operatorname{QSym}_{\mathbb{Q}}$ be an arbitrary quasisymmetric function. Expand it in the unnormalized power-sum bases, with $\psi_\alpha$ of type I and $\phi_\alpha$ of type II, so that
    $$
    f=\sum_\alpha a_\alpha\psi_\alpha=\sum_\alpha b_\alpha\phi_\alpha.
    $$
    If $a_\alpha=b_\alpha$ for every composition $\alpha$, must $f$ be invariant under every finite permutation of the variables?

## Source or original work

    Jean-Christophe Aval, Karimatou Djenabou, and Peter R. W. McNamara, Quasisymmetric functions distinguishing trees, Algebraic Combinatorics, volume 6, issue 3, 2023, pages 595–614. Page 611, Section Five, subsection Two, the unnumbered question immediately after Equation Eleven.

## Definitions and assumptions

    Work over the rationals in the graded ring of quasisymmetric functions. For a composition $\alpha=(\alpha_1,\ldots,\alpha_\ell)$, its parts are positive integers and its monomial quasisymmetric function is
    $$
    M_\alpha=\sum_{1\le i_1<\cdots<i_\ell}x_{i_1}^{\alpha_1}\cdots x_{i_\ell}^{\alpha_\ell}.
    $$
    Write $\beta\succeq\alpha$ when $\beta$ is obtained by summing consecutive nonempty blocks $B_1,\ldots,B_{\ell(\beta)}$ of $\alpha$. These blocks are uniquely determined by $\alpha$ and $\beta$. For a block $B=(b_1,\ldots,b_r)$ put
    $$
    \pi(B)=\prod_{j=1}^{r}(b_1+\cdots+b_j),\qquad
    \operatorname{sp}(B)=r!\prod_{j=1}^{r} b_j.
    $$
    The unnormalized bases have the monomial expansions
    $$
    \psi_\alpha=\sum_{\beta\succeq\alpha}\frac{M_\beta}{\prod_{i=1}^{\ell(\beta)}\pi(B_i)},\qquad
    \phi_\alpha=\sum_{\beta\succeq\alpha}\frac{M_\beta}{\prod_{i=1}^{\ell(\beta)}\operatorname{sp}(B_i)}.
    $$
    The empty composition indexes the constant $1$, with the empty product equal to $1$. For a quasisymmetric function, symmetry is equivalent to equality of its monomial basis coefficients at any two compositions that are rearrangements of one another.
