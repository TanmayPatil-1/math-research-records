# A rational certificate and a slightly better cyclic coefficient

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

This is an appendix to [the three-template construction](Cyclic-templates.md). The same substitution lemma and the same three weight functions give a smaller coefficient with longer finite tables. In particular
$$
 \limsup_{n\to\infty}\frac{\sigma(n)}{n\log_2n}
 \le 1.63811039925 .
$$
The bound applies to the logarithmic deficit in the cyclic quartet problem via the same [polygon conversion](../post-pair/Cyclic-frames.md). The tables below are an optional numerical refinement. The shorter templates in the main argument already prove a bound below $1.641$.

## 1. The finite check

Use [template-655.txt](template-655.txt) with the notation in [Section 3](Cyclic-templates.md). The capital letter $Z$ always denotes the marked hub, and lowercase letters denote all other hubs. The three templates have respectively $29,32,32$ slots with $14,14,10$ designated pairs. The witness test succeeds for all $798,978,982$ required ordered pairs. The [standalone certificate checker](check_rational.py) uses the common [verification routines](check_templates.py) and the standard Python library. Run it with `python3 check_rational.py`. The search procedure plays no role in the verification.

Write $R_i(t)$ for the $i$th row of the augmented matrix $(M(t)\mid v(t))$. In the following lists each entry is a list of exponents of monomials with coefficient one. Repeated exponents contribute repeatedly.

~~~text
R0   [3,4,6,11]    [6,8,8,8,11]     [3,7,9,11,11]   [13]
R1   [5,6,10,11,11] [4,8,9,10,10,10] [3,8,9]        [6,10,11,11]
R2   [17]           [3,8,13,15]       [4,6,8,11,13]  [5,8,8,8,10,13,13,13,15,17,19,19]
~~~

For instance a designated pair in template $i$ with slot degrees $d_1,d_2$ has adjusted charges $a_j=d_j-1+i\mathbf 1_{\text{slot }j\text{ in suffix}}$. It contributes one copy of $\min(a_1,a_2)$ to column $|a_1-a_2|$, numbering columns from zero. All differences are at most two. A singleton of degree $d$ contributes $d$ or $d+i$ to column three according to its group. These rules give the four columns above directly.

## 2. Rational bound without solving an equation

Take
$$
 t=\frac{131}{200},\qquad
 z=\frac1{100000}(100000,83859,75676)^\top .
$$
Direct substitution in the short exponent lists gives
$$
 M(t)z+v(t)-z > \frac7{100000}(1,1,1)^\top .
$$
Let $U_k$ be the vector of the three input weights at step $k$, starting with the directed four-cycle in every position. Then $U_0\ge b z$ for some $0<b\le1$. Whenever $U_k\ge b z$ with $0<b\le1$, the recurrence gives
$$
 U_{k+1}\ge b(M(t)z+v(t))\ge b(1+7/100000)z .
$$
After finitely many steps $U_{k,0}>1$. This alone yields the explicit coefficient $1/\log_2(200/131)=1.63818091687\ldots$ by the conversion.

## 3. Limit of this particular recurrence

For $0\le t\le0.655$, direct substitution at the upper endpoint gives $M(t)w<0.99 w$ for $w=(100,81,68)^\top$. Thus the uniform convergence proof of [Section 4](Cyclic-templates.md) applies unchanged. The first coordinate of $(I-M(t))^{-1}v(t)$ is strictly increasing and takes value one at the unique $q$ in the rational interval
$$
 65498806958651504916 < 10^{20}q < 65498806958651504917 .
$$
The checker verifies both signs by exact rational elimination. For every $t>q$ sufficiently close to $q$, some finite input has weight greater than one. Hence the limiting coefficient is at most $-1/\log_2 q=1.63811039924719\ldots$.


The rounded upper bound $1.63811039925$ can be certified without floating point. With $z>1$ and $a=(z-1)/(z+1)$, sum the first twenty terms of $2\sum_{j\ge0}a^{2j+1}/(2j+1)$ for $\ln z$. The omitted tail lies between zero and $2a^{41}/(41(1-a^2))$. Apply the upper estimate to $\ln 2$ and the lower one to $\ln(1/q_+)$, where $q_+$ is the rational upper endpoint of the bracket. [The certificate checker](check_rational.py) makes this comparison with exact fractions.
