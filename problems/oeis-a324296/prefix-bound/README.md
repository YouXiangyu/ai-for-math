# A sharp bound for powers beginning with 99 or 100

**For every positive integer `n`, A306540(n) is at most 231, and A306540(101) is exactly 231.** The entry asks for the least positive exponent for which the decimal expansion of `n^k` begins with 99 or 100. Its convention allows zeros after the decimal point, so the bases 1 and 10 both have least exponent 1. Robert Israel’s earlier compactness argument establishes the existence of a uniform bound. [OEIS A306540](https://oeis.org/A306540) · [Israel’s proof](https://oeis.org/A217157/a217157.pdf)

For a positive integer `x`, the prefix condition is equivalent to the existence of a nonnegative integer `m` such that

\[
99\,10^m\le 100x<101\,10^m.
\]

Below `10^m` this is the prefix 99. At and above `10^m` it is the prefix 100, including the source’s decimal-zero convention. The upper endpoint is excluded because its prefix is 101.

Apply Dirichlet approximation to `θ = log₁₀ n`. Among the 232 points `0, θ, …, 231θ` on the unit circle, two have circular distance at most `1/232`, since otherwise their 232 cyclic gaps would sum to more than 1. Subtracting their distinct indices gives `1 ≤ k ≤ 231` and an integer `m` such that `|kθ−m| ≤ 1/232`. Since `θ ≥ 0` and the error is less than 1, `m ≥ 0`.

Exact integer exponentiation gives `101^232 > 10·100^232` and `100^232 > 10·99^232`. Consequently `99/100 < 10^(−1/232)` and `10^(1/232) < 101/100`. Exponentiating the approximation now puts `100·n^k` strictly between `99·10^m` and `101·10^m`. This proves the asserted uniform bound.

For sharpness, let `n=101`. For `1 ≤ k ≤ 230`, the ratio `(101/100)^k` is at least `101/100` and less than `99/10`, as follows by checking the upper endpoint `k=230`. Thus `100·101^k` is at least `101·10^(2k)` and less than `99·10^(2k+1)`. It lies between two consecutive permitted windows. The uniform theorem forces the first hit to occur at 231. Directly, `101^230` begins with 986088672614515 and `101^231` begins with 995949559340661.

`A306540.lean` checks the prefix equivalence, the upper bound, and sharpness in Lean 4.33.1. `check_sharpness.py` independently checks the two strict rational inequalities, the first 231 powers of 101, and the small-base convention using integer arithmetic and decimal strings. The separate Left to Solve target A324296 asks for two adjacent equal digits at an exponent at most 16. That stronger threshold remains open. [A324296](https://oeis.org/A324296)
