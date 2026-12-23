# New divisor prefixes by adaptive denominator ranges

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean statements](formal/README.md) · [Finite examples](checks/examples.py) · [Checks](https://github.com/Javilop/erdos-468-divisor-prefixes/actions)

**Javi Lopez · 23 December 2026.** A partial answer to the first question of [Erdős #468](https://www.erdosproblems.com/468).

List the divisors of $n$ greater than one in increasing order and take all nonempty prefix sums. Write $a(n)$ for the number of these sums that occur for the first time at $n$. For example, 12 gives $2,5,9,15,27$, of which the last three are new.

For some absolute $c,C>0$ and all sufficiently large real $t$, at least
$t\exp(-C\sqrt{\log t\log\log t})$ integers $n$ in $[t/2,t]$ satisfy

$$
a(n) \ge c\frac{\sqrt{\log t}}{(\log\log t)^{e^\gamma-1/2}}.
$$

Here $\gamma$ is Euler's constant. This improves the lower bound $(\log t\log\log t)^{1/6}$ in [Wen Zhang, Theorem 1](https://hexagonmath.org/pdf/2612.01571v2), retaining the form of the witness count. Theorem 1 is a lower bound for large values. It gives neither the maximal order nor a typical value.

## How to check Theorem 1

The proof is written and self-contained apart from standard results identified in the paper. Its predecessor is Zhang's two-prime argument. Reference [5] and the attribution on page 9 identify the source, license and changes.

1. Pages 2–3, Lemma 1. Randomly omit selected prime powers. The fixed multiple $S^+$ removes any independence assumption about the gcd. Fourier inversion handles small prime powers and Hamming balls handle large ones.
2. Pages 3–4, Lemmas 2–3. Count exceptional choices separately before fixing the denominator range of a competing prefix.
3. Page 5, Lemma 4. Compare the lower bound (7) twice with an Euler product after removing an initial harmonic sum. The second comparison forces a large product of primes above the current cutoff. Its logarithm dominates the cost of summing over all possible cuts.
4. Pages 5–7, Section 5. The second subcase of Section 5.4 uses an extra congruence from (11) even if the primes contributing to the new modulus do not divide the fixed base.
5. Pages 7–8, Sections 6–7. The support argument eliminates the zero offset. The final union uses the saving in Section 5.3 and the factor $2^Q$. Check the choice of $y$ against both inequalities of (6).

## Reproduce the checks

Use Python 3.9 or later, Lean 4.36.0 with leanchecker, Poppler and either Tectonic or pdfLaTeX. Run at the repository root.

```sh
sha256sum --check SHA256SUMS     # macOS: shasum -a 256 -c SHA256SUMS
python3 -B checks/examples.py
(cd formal && python3 -B verify.py)
bash checks/build.sh
```

The example script enumerates 132 targets, 51 new targets and 355 earlier matches (a target can have several matches). It checks 344 instances of the offset identities and 25 of the extra congruences, including four composite moduli. It exercises cases where removing a cutoff or using an incorrect divisor list fails.

Lean checks five finite arithmetic lemmas. Each has a separate signature test and an altered conclusion that must fail. The runner reports axioms and replays all imports in a fresh kernel. These tests do not certify the asymptotic proof.

Javi Lopez used OpenAI Codex (GPT-6) extensively for research, proof development, review, programming and writing. Claude independently reviewed the preliminary arguments. [MIT for code](LICENSE) and [CC BY 4.0 for the paper and data](LICENSE-DATA).
