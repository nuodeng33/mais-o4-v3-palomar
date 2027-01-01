# Coherence caps for tied ReLU reconstruction

This guide follows [version 3 of the paper](https://doi.org/10.5281/zenodo.25299726).
The links below locate the 17 theorems and four definitions selected in
[comparator.json](comparator.json). The first two definitions return finite
sets of real numbers. The other two build decision trees that branch on
signs of polynomials with rational coefficients.

## Sections 1–4 · Model and optimizers

The [model](statement/O4V3PalomarChallenge.lean#L43-L69) has $m$ input
features and $n$ hidden dimensions. Each input coordinate independently
equals zero with probability $S$ and otherwise is uniform on $[0,1]$.
Write $q=1-S$ for the probability of the uniform component and
$V(S)=(1-S)(1+3S)/12$ for the variance of one coordinate.

Let $W$ be a real $n\times m$ matrix with columns $w_i$, let $b$ be a real
bias vector of length $m$, and put $G=W^\top W$. With preactivation
$a_i(x)=b_i+(Gx)_i$, the error of output row $i$ is
$r_i=\mathbb E[(x_i-\max(0,a_i(x)))^2]$. The loss is the sum of these
errors. The coherence cap $c$ requires, for every $i\ne j$,

$$
|G_{ij}|\le c\sqrt{G_{ii}}\sqrt{G_{jj}}.
$$

This allows zero columns. Write $F_{m,n}(S,c)$ for the infimum of the loss
over all pairs $(W,b)$ satisfying the cap. An optimizer is a feasible pair
whose loss equals that infimum. At $c=1$ every pair is feasible.
The **first attaining cap** $c_\ast$ is the least $c\in[0,1]$ with
$F_{m,n}(S,c)=F_{m,n}(S,1)$.

[MAIS.O4.Rank.attainment](proof/MAISO4Compact.lean#L79) proves that an
optimizer exists for **all natural numbers $n,m$**, including zero, whenever
$0\le S<1$ and $0\le c\le1$. There is no ordering requirement on $n,m$.

[MAIS.O4.Rank.theorem1](proof/MAISO4Compact.lean#L105) assumes $2\le n<m$
and $0\le S<1$. At every $0\le c<1/n$ the frontier equals $(m-n)V(S)$.
It is strictly smaller at $c=1/n$. The first attaining cap exists and
satisfies $c_\ast\ge1/n$. The threshold for strict improvement can thus be
identified without asserting that the unrestricted optimum is reached
there.

[MAIS.O4.Rank.proposition2](proof/MAISO4Rank.lean#L59) concerns **every
optimizer** for $n<m$, $0\le S<1$ and $c\ge0$, with no upper bound on $c$.
The matrix $W$ has full row rank $n$. Each row satisfies $r_i\le V(S)$,
and for each $i$ the following three conditions are equivalent.

1. The column $w_i$ lies outside the span of the other columns.
2. Output $i$ has zero expected squared error.
3. The bias $b_i$ is zero and row $i$ of $G$ is the $i$th standard basis
   row. Equivalently, $b_i=0$ and $w_i$ has unit length and is orthogonal
   to every other column.

These equivalences assume optimality. They characterize which outputs
are reconstructed exactly within an optimizer.

[MAIS.O4.Dense.dense_side](proof/MAISO4DenseSide.lean#L23) assumes
$n\ge3$, $m=n+1$ and $0\le S\le1/16000$. The unrestricted losses satisfy

$$
F_{m,n}(S,1)+\frac{103253}{40500000000}\le F_{3,2}(S,1).
$$

For every unrestricted optimizer in these dimensions, every unit vector
spanning the kernel of $W$ has at least four nonzero coordinates.

### Two finite sets and the stationary equations

**Definition 1.** [MAIS.O4.Select.candidates](proof/MAISO4LocalProgram.lean#L101)
takes $n,m,S$ and returns a finite set of loss values.
[MAIS.O4.Select.candidates_iff](proof/MAISO4LocalProgram.lean#L104) says
that for arbitrary natural $n,m$ and $0\le S\le1$, a real $z$ belongs to
this set exactly when some unrestricted local minimum in the joint
variables $(W,b)$ has loss $z$. The local minimum may be non-strict.

**Definition 2.** [MAIS.O4.Select.caps](proof/MAISO4Selector.lean#L25)
takes $n,m,S$ and a target loss $z$, and returns a finite set of caps.
[MAIS.O4.Select.caps_iff](proof/MAISO4Selector.lean#L29) assumes $n\le m$,
$0\le S<1$ and specifically $z=F_{m,n}(S,1)$. Under those hypotheses a
real $c$ belongs to the set exactly when it is the least cap attaining
the unrestricted loss. The output uses $c$ itself, before squaring.

[MAIS.O4.Select.selector](proof/MAISO4Selector.lean#L77) assumes $n\le m$
and $0\le S<1$ with $S$ algebraic over the rationals. Define $u_i(x)$
to equal $a_i(x)-x_i$ when $a_i(x)>0$ and zero otherwise, including at
the kink. Put $B_{ij}=\mathbb E[u_i(x)x_j]$. Each candidate loss is
algebraic and occurs at some pair satisfying the stationary equations
$W(B+B^\top)=0$ and $\mathbb E[u_i]=0$ for every $i$.

The least candidate is $z=F_{m,n}(S,1)$ and the second set at $z$ is
the singleton $\{c_\ast\}$. Both $z$ and $c_\ast$ are algebraic. Among
$h\in[0,1]$, exactly those in $[c_\ast^2,1]$ admit a stationary pair at
loss $z$ with $G_{ij}^2\le hG_{ii}G_{jj}$ for every $i\ne j$.

## Section 5 · Frontier, exact evaluation and optimizer recovery

### Evaluating the frontier

**Definition 3.** [MAIS.O4.V2.Assembly.table](proof/O4V2Assembly.lean#L164)
takes $n,m$ with $m>0$ and builds a Boolean sign tree.
[MAIS.O4.V2.Assembly.correct](proof/O4V2Assembly.lean#L166) proves that
for $0<n\le m$, $0<q<1$, $0\le h\le1$ and any real threshold $y$,
the tree accepts $(q,h,y)$ exactly when $F_{m,n}(1-q,\sqrt h)\le y$.
Here $h$ is the **squared** cap.

[MAIS.O4.V2.Assembly.theorem3](proof/O4V2Assembly.lean#L172) assumes
$2\le n<m$ and $0<q<1$. It gives the decision guarantee above and two
finite searches on real inputs. For each search, specialize the test
polynomials in all but one variable. Take the real roots of the nonzero
specializations in the indicated interval, adjoin both endpoints, and
keep the points the tree accepts.

1. Fix any $c\in[0,1]$, set $h=c^2$ and vary $y$ in
   $[0,(m-n)V(1-q)]$. The least retained value equals $F_{m,n}(1-q,c)$.
2. Use the first search at $c=1$ to obtain the unrestricted loss $L$.
   Fix $y=L$ and vary $h$ in $[0,1]$. The square root of the least
   retained value is the first attaining cap.

[MAIS.O4.V2.Exact.effective](proof/O4V2Search.lean#L296) gives a separate
certificate search for each fixed $2\le n<m$. Its two gates take names
of algebraic numbers $0<q<1$ and $c\in[0,1]$. Each name is a rational
polynomial and an **open** rational interval containing the named number
as its unique real root. The first search computes $F_{m,n}(1-q,c)$ and
the second computes the first attaining cap at $S=1-q$. For every
sufficiently large search cutoff a certificate is returned. At any
cutoff, every returned certificate has a defining polynomial with a
root in its **closed** rational interval, and its output polynomial
evaluates to the claimed answer at every such root.

### Matrix order and coordinate decisions

The triangular chart sets $W_{rj}=0$ for $r>j$. Its coordinates are the
remaining entries of $W$ together with all biases. Put $T=m(m+3)$.
[MAIS.O4.V2.Assembly.actual_size](proof/O4V2Dimension.lean#L42) assumes
$n\le m$ and a chart whose polynomial body has total degree at most
$T+6$ in the chart coordinates. For any real specialization $q,h,y,\delta$,
write $p$ for the specialized body and set
$\lambda=((T+8)\delta^{2T+3})^{-1}$, with inverse zero at zero as in Lean.
The quotient by the equations $X_i^{T+7}=\lambda\,\partial_i p$ for all
chart coordinates has real vector-space dimension

$$
(T+7)^{nm-n(n-1)/2+m}.
$$

This is the order of the corresponding multiplication matrices. The
formalization uses symmetric congruence for signatures. It makes no
claim to materialize both large sign tables, execute the literal
Descartes sign-list procedure, or bound practical running time.

**Definition 4.** [MAIS.O4.V2.Recover.test](proof/O4V2Choose.lean#L52)
takes an ordering of all chart coordinates and a coordinate $i$.
It builds a Boolean sign tree for a proposed upper bound $a$. Its other
inputs are $q,h,y$ and the values of coordinates preceding $i$ in that
order. The unused entries in the input vector are padded with zeros.

[MAIS.O4.V2.Recover.correct](proof/O4V2Choose.lean#L54) holds for
$0<q<1$, $h\ge0$, any real $a,y$ and any prefix. The tree accepts
exactly when the prefix has a completion in the chart with coordinate
$i$ at most $a$, loss at most $y$ at $S=1-q$, and both constraints

$$
G_{jk}^2\le hG_{jj}G_{kk}\quad(j<k),\qquad
\|W\|_F^2+\|b\|^2\le M^2,\qquad
M=\sqrt{\frac{1+16m/3+m(1+16m/3)^2}{q^2}}.
$$

The prefix decision itself requires neither $n\le m$ nor $h\le1$.

### Recovering one optimizer

Both recovery theorems assume $0<n\le m$, $0<q<1$ and $0\le h\le1$.
Fix any coordinate order and set $L=F_{m,n}(1-q,\sqrt h)$. Each theorem
produces one optimal chart vector $w$ whose coordinates satisfy its
rule **simultaneously**. At each step the earlier values are fixed to
the corresponding entries of $w$.

[MAIS.O4.V2.Recover.recover](proof/O4V2Recovery.lean#L182) identifies
$w_i$ as the least bound $a$ for which the
[perturbed test](statement/O4V3PalomarChallenge.lean#L423-L454) holds
for every sufficiently small positive $\delta$. This test asks for a
positive local maximum of a penalized score inside a slightly enlarged
ball. To describe the score at a trial chart vector $v$, let $\ell(v)$
be its loss and $R=q^2(M^2-\|v\|^2)$ its radius slack. Let $s_k$ range
over $R$, the cap slacks $hG_{jj}G_{kk}-G_{jk}^2$ for $j<k$, the two
signed differences $\pm(v_j-w_j)$ for each earlier coordinate, and
$a-v_i$. Write $D=(\prod_{j\le k}G_{jk})(\prod_j G_{jj})$ and
$J=\sum_j v_j^{T+8}$. The test requires $1+R>0$ and a sign
$\sigma\in\{-1,1\}$ with $\sigma D>0$ at the positive local maximum of

$$
\delta\sigma D(1+R)(L+\delta-\ell(v))
-\sum_k\min(0,s_k+\delta)^2-\delta^{2T+3}J.
$$

The [limit equivalence](proof/O4V2Recovery.lean#L137) shows that eventual
success is exactly the existence of a completion satisfying the original
closed constraints at loss at most $L$.

[MAIS.O4.V2.Recover.ordered_coordinate](proof/O4V2Choose.lean#L107)
gives the finite root version. Apply the coordinate tree at the fixed
prefix and $y=L$, varying $a$ in $[-M,M]$. Then $w_i$ equals the least
accepted root or endpoint. The choice of order is arbitrary, and no
uniqueness of the global optimizer is required.

### A certified degree-nine example

[MAIS.O4.V2.Pencil.physical_certified](proof/O4V2Global.lean#L10) concerns
the original global loss $y=F_{3,2}(3/4,1/2)$, with $q=1/4$. The
[explicit polynomials and tests](statement/O4V3PalomarChallenge.lean#L791-L856)
give a closed isolating interval $[1985/86218,3947/171437]$. The value
$y$ lies strictly inside and is the only root of $E$ in that interval.

In the polynomial quotient by $N(b)$, write $D(f)$ for the determinant
of multiplication by $f$ and $K_t=(t-1/4)H+3C^2$. The characteristic
polynomial $\chi$ of multiplication by $-K_0/H$ has degree nine and
vanishes at $y$. For all real $t$, $D(K_t)=\chi(t)D(H)$ with $D(H)\ne0$.
The signed count using both guards $b(1/2-b)>0$ and $K_t(b)>0$ is
one when $t>y$ and zero otherwise. In particular it changes from zero
to one between the two endpoints. This selects the physical branch
without identifying every determinant root with a physical loss.

## Section 6 · Behavior at the endpoint

Set $P_q(c)=F_{3,2}(1-q,c)$.
[MAIS.O4.Endpoint.fixed_density](proof/MAISO4Expansion.lean#L66) first
fixes any sufficiently small positive $q$. The
[coefficients](statement/O4V3PalomarChallenge.lean#L78-L111)
$\alpha(q)$ and $\beta(q)$ are positive. As $c$ approaches $1$ from
below,

$$
P_q(c)=P_q(1)+\alpha(q)(1-c)+\beta(q)(1-c)^{3/2}
       +o\!\left((1-c)^{3/2}\right).
$$

No function real analytic at $1$ agrees with $P_q$ throughout a left
neighborhood of $1$. In separate limits as $q\to0^+$,
$\alpha(q)/q\to1/3$ and $\beta(q)/q^2\to\sqrt{2}/8$.

[MAIS.O4.Endpoint.no_finite_partition](proof/MAISO4Main.lean#L32)
rules out the following representation for every sufficiently small
positive $q$. Choose any finite $k\ge1$ and knots
$0=x_0<x_1<\cdots<x_k=1$. On each open interval $(x_{j-1},x_j)$
one would need a function agreeing there with $P_q$ and **real analytic
at that piece's right endpoint $x_j$**. Even without requiring agreement
at the knots, the last piece would give the forbidden extension at $1$.
The result leaves open representations requiring analyticity only in
the interiors.

## Source map and boundaries

[MAISO4Main](proof/MAISO4Main.lean) collects the results of Sections 1–4
and 6. [O4V2Index](proof/O4V2Index.lean) collects the general constructions
in Section 5, and [O4V2Global](proof/O4V2Global.lean) proves its numerical
example. The separate phase-cell, planar grid and cap-approximation
supplements, later curvature work, a general explicit phase diagram and
extensions to other models lie outside this scope.
