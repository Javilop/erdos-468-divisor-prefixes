# Finite arithmetic for the divisor prefix argument

[Exceptional.lean](Exceptional.lean) uses Lean 4.36.0 with `import Init`. It proves five statements about divisibility and counting. All theorems are in the namespace `Exceptional`.

## Exceptional frequencies

Let $M,h,D,K,T,C$ be natural numbers with $0<h<M$, $D>0$ and $MT\le D^{C+1}$. Take any list of pairwise coprime integers $s\in[D,K]$ for which there is an integer $a$ satisfying

$$
   as\equiv h\pmod M, \qquad |a|K<MT.
$$

The theorem `exceptional_count` bounds the length of this list by $2CT$. The frequency $h$ can share a factor with $M$. The proof places $s$ among the divisors of one of

$$
    h+tM,\qquad M-h+tM,\qquad 0\le t<T.
$$

Every such number is positive and less than $D^{C+1}$. By `divisor_cover` each accounts for at most $C$ members of the list.

For the application one may take $D=\lfloor K/2\rfloor$, $T=\lceil K/L^2\rceil$, and $C=32$. A centered representative $a$ of $h s^{-1}$ with $|a|<M/L^2$ satisfies the displayed inequalities. The size condition follows for sufficiently large $y$ from $L=\log y$, $M\le y^{8}$, and $K\ge\lfloor y^{4/5}\rfloor$. This is one choice of parameters for the counting step in the paper. The local parameter D in this paragraph denotes a lower bound for the primes rather than the cutoff used in the paper.

## New prime divisors

* `exclude_new_factor` starts with $B'v=BJ$, $\gcd(q,B)=1$ and $q^2\nmid J$. If $q\mid B'$ would imply $q^2\mid B'$, it follows that $q\nmid B'$.
* `exclude_new_power` allows a factor $q^f$ in the integer that clears denominators. In $B'v=EJ$ write $E=q^fR$ with $\gcd(q,R)=1$. Given $q^k\nmid J$ and $q\mid B'\Rightarrow q^{f+k}\mid B'$, the theorem proves $q\nmid B'$. Here $q>0$, and in the application $J=BU_j$.
* `exponent_floor` takes $q\equiv1\pmod d$, $d>1$, $a>0$ and a factorization of $1+q+\cdots+q^a$ into factors congruent to $0$ or $1$ modulo $d$. It proves $a+1\ge d$.

The written proof supplies the factorizations, valuations, estimates for the Fourier coefficients, probability bounds and the remaining collision argument. The asymptotic result is outside the scope of this Lean file.

## Verification

With Lean 4.36.0 and its `leanchecker` on the path, run `python3 verify.py`. The script compiles the source in a temporary directory, checks the five statements with separate proof terms, examines their axiom dependencies and rejects an altered conclusion for each statement. It also runs `leanchecker --fresh Audit`, which replays the audit and all imported declarations in a fresh kernel environment. Only `propext` and `Quot.sound` are allowed as dependencies.

The arithmetic tests include equality in the counting bound with $M=24$, $h=10$, $K=7$, $D=5$, $C=T=1$. The two entries $5,7$ have representatives $2,-2$. Further tests cover equality in the exponent bound for $q=7,d=3,a=2$, and a counterexample when the square divisibility assumption is removed.
