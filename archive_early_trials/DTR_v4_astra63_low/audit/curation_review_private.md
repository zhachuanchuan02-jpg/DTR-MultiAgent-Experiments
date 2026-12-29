# 阶段 0 私有选题复核

Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)

按 selection.txt 各行前五题锁定探针，列优先交错。仅匿名化、去注释和空白规整，无数学改写。声明带 sorry 仅检验可陈述性；十个单 tactic 失败不是无解证据。

FormalMATH：逐题对照 refined_statement、量词、数域、边界与目标；分类题注明只取必要方向的情形，不将其称为完整分类证明。未机械证明真值或自然语言等价。剔除例：F4894 无限集 ncard、F2369 自然数除法、F4759 量词范围、F1353 值域缺失、F5146 阶乘语法不兼容。

排重：原名/别名、声明 SHA-256、旧库可用类型哈希、旧 FormalMATH 原文/解答/别名精确匹配，再以去空白及短变量归一两种 SequenceMatcher 最大值比较。近似 ≥0.88 阻断，≥0.70 复核。已排除 T46/T125/T175/T206/T24 等异名同题。相似度不能证明无数学等价改述。

## V4P02 · F3906 · omni · 3497 字符

Determine all integers $k$ such that there exists infinitely many positive integers $n$ [b]not[/b] satisfying 
\[n+k |\binom{2n}{n}\]
 Prove that the answer is: k \neq 1

```lean

theorem DtrGoal (k : ℤ) : (∀ N : ℕ, ∃ n : ℕ, n > N ∧ ¬(n + k) ∣ Nat.choose (2 * n) n) ↔ k ≠ 1 := by
```

k 为整数，n 任意大，中央二项式不整除的例外为 1。

## V4P07 · F1109 · olympid · 3645 字符

Martin cherche à remplir chaque case d'une grille rectangulaire ayant 8 lignes et n colonnes avec l'une des quatre lettres $\mathrm{P}, \mathrm{O}, \mathrm{F}$ et M de sorte que pour toute paire de lignes distinctes, il existe au plus une colonne telle que ses intersections avec les deux lignes sont des cases ayant la même lettre. Quel est le plus grand entier n tel que cela est possible?
 Prove that the answer is: 7

```lean
open Finset
theorem DtrGoal (n : ℕ) : (∃ f : Fin 8 → Fin n → Fin 4, ∀ i j : Fin 8, i ≠ j → Set.ncard {k : Fin n | f i k = f j k} ≤ 1) ↔ n ≤ 7 := by
```

八行四字母，任意两行至多同列相同一次，n≤7。

## V4P09 · F2399 · olympid · 3428 字符

Vind de kleinst mogelijke waarde van

$$
x y+y z+z x+\frac{1}{x}+\frac{2}{y}+\frac{5}{z},
$$

voor positieve reële getallen $x, y$ en $z$.
 Prove that the answer is: 3 \sqrt[3]{36}

```lean
open Real
theorem DtrGoal  : IsLeast {t : ℝ | ∃ x y z : ℝ, x > 0 ∧ y > 0 ∧ z > 0 ∧ t = x * y + y * z + z * x + 1 / x + 2 / y + 5 / z} (3 * 36 ^ ((1 : ℝ) / 3)) := by
```

正实三元组，IsLeast 包含取到性，核对实立方根。

## V4P12 · F3887 · omni · 5187 字符

Let $\mathbb{N}$ denote the set of positive integers. Find all functions $f : \mathbb{N} \rightarrow \mathbb{N}$ such that for positive integers $a$ and $b,$ \[f(a^2 + b^2) = f(a)f(b) \text{ and } f(a^2) = f(a)^2.\]
 Prove that the answer is: The only function \( f \) that satisfies the given conditions is \( f(n) = 1 \) for all positive integers \( n \).

```lean

theorem DtrGoal (f : ℕ+ → ℕ+) : (∀ a b, f (a ^ 2 + b ^ 2) = f a * f b ∧ f (a ^ 2) = f a ^ 2) ↔ ∀ n, f n = 1 := by
```

ℕ+ 上的两条件，常 1 解为双向刻画。

## V4P14 · F5003 · olympid · 6881 字符

MNG   Let $a$ and $b$ be distinct integers greater than 1 . Prove that there exists a positive integer $n$ such that $\left(a^{n}-1\right)\left(b^{n}-1\right)$ is not a perfect square.

```lean
open Nat BigOperators
theorem DtrGoal {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) : ∃ n : ℕ, 0 < n ∧ ¬(∃ k : ℕ, k^2 = (a^n - 1)*(b^n - 1)) := by
```

a,b>1 且不同，正指数下两次减法均无截断。

## V4P16 · F1263 · olympid · 7742 字符

Assume that a function $f: \mathbb{R} \rightarrow \mathbb{R}$ satisfies the following condition: For every $x, y \in \mathbb{R}$ such that $(f(x)+y)(f(y)+x)>0$, we have $f(x)+y=f(y)+x$. Prove that $f(x)+y \leqslant f(y)+x$ whenever $x>y$. (Netherlands)

```lean

theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x y : ℝ, (f x + y) * (f y + x) > 0 → f x + y = f y + x) : ∀ x y : ℝ, x > y → f x + y ≤ f y + x := by
```

实函数乘积严格正才触发等式，x>y 的方向一致。

## V4P17 · F932 · olympid · 4173 字符

Soit P et Q deux polynômes à coefficients réels, de degrés $\mathrm{n} \geqslant 0$. On suppose que le coefficient de $x^{n}$ de chacun de ces deux polynômes est égal à 1 et que, pour tout réel $x$, on a $P(P(x))=$ $\mathrm{Q}(\mathrm{Q}(\mathrm{x})$ ).
Prouver que $\mathrm{P}=\mathrm{Q}$.

```lean
open Polynomial
theorem DtrGoal {P Q : ℝ[X]} (hP : P.coeff P.natDegree = 1) (hQ : Q.coeff Q.natDegree = 1) (h : ∀ x : ℝ, P.eval (P.eval x) = Q.eval (Q.eval x)) : P = Q := by
```

两首一多项式，自复合相等已蕴含同次数。

## V4M001 · F4403 · olympid · 1924 字符

Let $a, b$ and $c$ be a positive real numbers such that $a b c=1$. Prove the inequality

$$
\left(a b+b c+\frac{1}{c a}\right)\left(b c+c a+\frac{1}{a b}\right)\left(c a+a b+\frac{1}{b c}\right) \geq(1+2 a)(1+2 b)(1+2 c)
$$

```lean

theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + 1 / (c * a)) * (b * c + c * a + 1 / (a * b)) * (c * a + a * b + 1 / (b * c)) ≥ (1 + 2 * a) * (1 + 2 * b) * (1 + 2 * c) := by
```

正数积为 1，核对三个因式。

## V4M058 · F4452 · olympid · 2015 字符

6. N6 (BLR) Prove that for every real number $M$ there exists an infinite arithmetic progression such that: (i) each term is a positive integer and the common difference is not divisible by 10 ; (ii) the sum of the digits of each term (in decimal representation) exceeds $M$.

```lean
open Nat
theorem DtrGoal (M : ℝ) : ∃ (a d : ℕ), a > 0 ∧ d > 0 ∧ ¬(10 ∣ d) ∧ ∀ n, (Nat.digits 10 (a + d * n)).sum > M := by
```

数位和，公差不被 10 整除，阈值为实数。

## V4M073 · F1005 · olympid · 8297 字符

Consider all polynomials $P(x)$ with real coefficients that have the following property: for any two real numbers $x$ and $y$ one has  $$ \left|y^{2}-P(x)\right| \leqslant 2|x| \quad \text { if and only if } \quad\left|x^{2}-P(y)\right| \leqslant 2|y| $$  Determine all possible values of $P(0)$. (Belgium) Answer. The set of possible values of $P(0)$ is $(-\infty, 0) \cup\{1\}$.
 Prove that the answer is: (-\infty, 0) \cup\{1\}

```lean

theorem DtrGoal {P : Polynomial ℝ} (hP : ∀ x y, |y^2 - P.eval x| ≤ 2 * |x| ↔ |x^2 - P.eval y| ≤ 2 * |y|) : P.eval 0 < 0 ∨ P.eval 0 = 1 := by
```

对称多项式条件，P(0) 取值只取必要性。

## V4M074 · F1085 · olympid · 5318 字符

Déterminer tous les triplets $(x, y, z)$ d'entiers naturels satisfaisant l'équation:

$$
2^{x}+3^{y}=z^{2}
$$
 Prove that the answer is: (0,1,2),(3,0,3),(4,2,5)

```lean

theorem DtrGoal (x y z : ℕ) : 2^x + 3^y = z^2 ↔ (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 3 ∧ y = 0 ∧ z = 3) ∨ (x = 4 ∧ y = 2 ∧ z = 5) := by
```

非负整数含 0，核对三组解。

## V4M077 · F4729 · olympid · 4536 字符

Soit $n$ un entier supérieur ou égal à 2 , et soit $a_{1}, a_{2}, \ldots, a_{n}$ des réels strictement positifs tels que $a_{1}+a_{2}+\ldots+a_{n}=1$. Démontrer que

$$
\sum_{k=1}^{n} \frac{a_{k}}{1-a_{k}}\left(a_{1}+a_{2}+\ldots+a_{k-1}\right)^{2}<\frac{1}{3}
$$

```lean
open Real
theorem DtrGoal {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1) : ∑ k, a k / (1 - a k) * (∑ i, if i < k then a i else 0) ^ 2 < 1 / 3 := by
```

n≥2，正权和 1，严格前缀下分母为正。

## V4M078 · F3782 · olympid · 4184 字符

Soit u un entier naturel non nul.
Démontrer qu'il n'existe qu'un nombre fini de triplets d'entiers naturels ( $a, b, n$ ) tels que $\mathrm{n}!=\mathrm{u}^{\mathrm{a}}-\mathrm{u}^{\mathrm{b}}$.
Note : on rappelle que $0!=1!=1$.

```lean
open Nat
theorem DtrGoal {u : ℕ} (hu : u ≠ 0) : {(a, b, n) : ℕ × ℕ × ℕ | n ! = u ^ a - u ^ b}.Finite := by
```

阶乘为正，Nat 截断减法不会引入额外解。

## V4M081 · F4258 · omni · 3411 字符

Do there exist polynomials $a(x), b(x), c(y), d(y)$ such that $1 + x y + x^2 y^2 = a(x) c(y) + b(x) d(y)$ holds identically?
 Prove that the answer is: No, there do not exist such polynomials.

```lean
open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
theorem DtrGoal  : ¬∃ (a b c d : Polynomial ℝ), ∀ x y : ℝ, 1 + x * y + x ^ 2 * y ^ 2 = a.eval x * c.eval y + b.eval x * d.eval y := by
```

二项分离秩的否定，实系数。

## V4M082 · F1265 · olympid · 2776 字符

Est-il possible de trouver un bloc de 1000 nombres entiers strictement positifs consécutifs qui contient exactement 5 nombres premiers?

```lean
open Nat
theorem DtrGoal  : ∃ n : ℕ, {p | p.Prime ∧ p ∈ Finset.Icc n (n + 999)}.encard = 5 := by
```

连续 1000 个数恰有 5 个素数；0 起区间已有超过 5 个素数，允许 0 不改变存在性。

## V4M084 · F2379 · olympid · 4824 字符

Determine all functions $f: \mathbb{R} \rightarrow \mathbb{R}$ satisfying the condition

$$
f\left(y^{2}+2 x f(y)+f(x)^{2}\right)=(y+f(x))(x+f(y))
$$

for all real numbers $x$ and $y$.
Proposed by Daniël Kroes, NLD
The answer is the functions $f(x)=x, f(x)=-x$ and $f(x)=\frac{1}{2}-x$.

```lean

theorem DtrGoal (f : ℝ → ℝ) : (∀ x y, f (y ^ 2 + 2 * x * f y + f x ^ 2) = (y + f x) * (x + f y)) ↔ (∀ x, f x = x) ∨ (∀ x, f x = -x) ∨ (∀ x, f x = 1 / 2 - x) := by
```

实函数三分支，含 1/2-x。

## V4M085 · F4719 · olympid · 2606 字符

Let $x, y \in \mathbb{R}$ be such that $x=y(3-y)^{2}$ and $y=x(3-x)^{2}$. Find all possible values of $x+y$.
 Prove that the answer is: \{0,3,4,5,8\}

```lean

theorem DtrGoal (x y : ℝ) (h₁ : x = y * (3 - y) ^ 2) (h₂ : y = x * (3 - x) ^ 2) : x + y = 0 ∨ x + y = 3 ∨ x + y = 4 ∨ x + y = 5 ∨ x + y = 8 := by
```

两个三次方程，和的五种值为必要方向。

## V4M086 · F5139 · olympid · 2702 字符

Prove that there exist infinitely many positive integers $n$ such that the largest prime divisor of $n^{4}+n^{2}+1$ is equal to the largest prime divisor of $(n+1)^{4}+(n+1)^{2}+1$.  (Belgium)

```lean

theorem DtrGoal  : ∀ N : ℕ, ∃ n : ℕ, n > N ∧ (Nat.primeFactors (n^4 + n^2 + 1)).max = (Nat.primeFactors ((n + 1)^4 + (n + 1)^2 + 1)).max := by
```

任意大 n 下两个正多项式值的最大素因子。

## V4M088 · F3147 · omni · 4116 字符

Determine all the functions \( f: \mathbb{R} \rightarrow \mathbb{R} \) such that \( f\left(x^{2}+f(y)\right)=f(f(x))+f\left(y^{2}\right)+2f(xy) \) for all real number \( x \) and \( y \).
 Prove that the answer is: f(x)=0 \text{ for all } x \text{ and } f(x)=x^{2} \text{ for all } x

```lean

theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x y, f (x^2 + f y) = f (f x) + f (y^2) + 2 * f (x * y)) : (∀ x, f x = 0) ∨ (∀ x, f x = x^2) := by
```

必要方向：零或平方，候选可直接代回。

## V4M089 · F4675 · olympid · 2551 字符

Trouver tous les nombres réels $x$ et $y$ tels que

$$
\left(x-\sqrt{x^{2}+1}\right)\left(y-\sqrt{y^{2}+1}\right)=1 \text { et }\left(x^{2}+y+2\right)\left(y^{2}+x+2\right)=8 .
$$
 Prove that the answer is: (x, y)=(1,-1) \text { et }(x, y)=(-1,1)

```lean
open Real
theorem DtrGoal  : {(x, y) : ℝ × ℝ | (x - sqrt (x ^ 2 + 1)) * (y - sqrt (y ^ 2 + 1)) = 1 ∧ (x ^ 2 + y + 2) * (y ^ 2 + x + 2) = 8} = {(-1, 1), (1, -1)} := by
```

根式与乘积两式，解集两个点。

## V4M090 · F2413 · olympid · 2695 字符

Zij $p>10$ een priemgetal. Bewijs dat er positieve gehele getallen $m$ en $n$ met $m+n<p$ bestaan waarvoor $p$ een deler is van $5^{m} 7^{n}-1$.

```lean
open Nat BigOperators
theorem DtrGoal {p : ℕ} (hp : p.Prime) (hp2 : 10 < p) : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m + n < p ∧ p ∣ 5^m * 7^n - 1 := by
```

p>10，正 m,n 之和小于 p，幂积减 1 不截断。

## V4M092 · F3158 · olympid · 4031 字符

Find all functions $f: \mathbb{R} \rightarrow \mathbb{R}$ satisfying

$$
f\left(x+y f\left(x^{2}\right)\right)=f(x)+x f(x y)
$$

for all real numbers $x$ and $y$.
 Prove that the answer is: f(x)=0 \quad \forall x \in \mathbb{R} \text{ and } f(x)=x \quad \forall x \in \mathbb{R}

```lean

theorem DtrGoal (f : ℝ → ℝ) : (∀ x y, f (x + y * f (x ^ 2)) = f x + x * f (x * y)) ↔ (∀ x, f x = 0) ∨ (∀ x, f x = x) := by
```

零及恒等函数的双向刻画。

## V4M093 · F2845 · blue_prove · 2511 字符

Promotion 3
Given that \(\alpha,\beta\in\left(0,\frac{\pi}{2}\right)\), prove that the necessary and sufficient condition for \(\alpha + \beta=\frac{\pi}{2}\) is \(\frac{\sin^{4}\alpha}{\cos^{2}\beta}+\frac{\sin^{4}\beta}{\cos^{2}\alpha} = 1\). 

```lean
open Real Set
theorem DtrGoal (α β : ℝ) (h₁ : α ∈ Ioo 0 (π/2)) (h₂ : β ∈ Ioo 0 (π/2)) : α + β = π/2 ↔ sin α ^ 4 / cos β ^ 2 + sin β ^ 4 / cos α ^ 2 = 1 := by
```

两锐角限制保证余弦非零，双向命题。

## V4M094 · F2397 · olympid · 2612 字符

Vind alle priemgetallen $p$ waarvoor het natuurlijke getal

$$
3^{p}+4^{p}+5^{p}+9^{p}-98
$$

hoogstens 6 positieve delers heeft.
Opmerking. Je mag gebruiken dat 9049 een priemgetal is.
 Prove that the answer is: 2, 3, 5

```lean
open Nat BigOperators
theorem DtrGoal (p : ℕ) (hp : p.Prime) : ((3^p + 4^p + 5^p + 9^p - 98).divisors.card ≤ 6) ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
```

p≥2，被减量至少 98，约数阈值为 6。

## V4M096 · F5067 · olympid · 3722 字符

Let $f$ be a function from the set of real numbers to itself that satisfies  $$ f(x+y) \leq y f(x)+f(f(x)) $$  for all real numbers $x$ and $y$. Prove that $f(x)=0$ for all $x \leq 0$.

```lean

theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x y, f (x + y) ≤ y * f x + f (f x)) : ∀ x ≤ 0, f x = 0 := by
```

增量任取实数，非正半轴含 0。

## V4M097 · F2324 · omni · 2507 字符

Let $a=\sqrt{17}$ and $b=i \sqrt{19}$, where $i=\sqrt{-1}$. Find the maximum possible value of the ratio $|a-z| /|b-z|$ over all complex numbers $z$ of magnitude 1 (i.e. over the unit circle $|z|=1$ ).
 Prove that the answer is: \frac{4}{3}

```lean
open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
theorem DtrGoal  : IsGreatest {x | ∃ z : ℂ, ‖z‖ = 1 ∧ x = ‖(Real.sqrt 17 - z) / (I * Real.sqrt 19 - z)‖} (4/3) := by
```

单位圆上复数比的模，分母非零，IsGreatest 含取到性。

## V4M098 · F5051 · olympid · 2582 字符

Find all pairs $(m, n)$ of nonnegative integers for which  $$ m^{2}+2 \cdot 3^{n}=m\left(2^{n+1}-1\right) $$  (Australia) Answer. $(6,3),(9,3),(9,5),(54,5)$.
 Prove that the answer is: (6,3),(9,3),(9,5),(54,5)

```lean

theorem DtrGoal  : {(m, n) : ℕ × ℕ | m^2 + 2 * 3^n = m * (2^(n + 1) - 1)} = {(6, 3), (9, 3), (9, 5), (54, 5)} := by
```

非负整数四对，核对指数 n+1。

## V4M099 · F4838 · olympid · 6633 字符

For any two different real numbers $x$ and $y$, we define $D(x, y)$ to be the unique integer $d$ satisfying $2^{d} \leqslant|x-y|<2^{d+1}$. Given a set of reals $\mathcal{F}$, and an element $x \in \mathcal{F}$, we say that the scales of $x$ in $\mathcal{F}$ are the values of $D(x, y)$ for $y \in \mathcal{F}$ with $x \neq y$.  Let $k$ be a given positive integer. Suppose that each member $x$ of $\mathcal{F}$ has at most $k$ different scales in $\mathcal{F}$ (note that these scales may depend on $x$ ). What is the maximum possible size of $\mathcal{F}$ ? (Italy)
 Prove that the answer is: 2^k

```lean
open Real Set
open scoped BigOperators
theorem DtrGoal {k : ℕ} (hk : 0 < k) : IsGreatest {n | ∃ F : Finset ℝ, F.card = n ∧ ∀ x ∈ F, {d | ∃ y ∈ F, y ≠ x ∧ d = ⌊logb 2 (abs (x - y))⌋}.encard ≤ k} (2 ^ k) := by
```

正 k，去掉自身，按距离的 floor log2 区分尺度并取最大。

## V4M100 · F995 · olympid · 2594 字符

Pour une fonction $f$ et $n$ un entier strictement positif, on note $f^{n}$ la composée $n$-ième de f définie par $\mathrm{f}^{\mathrm{n}}=\mathrm{f} \circ \mathrm{f} \circ \ldots \circ \mathrm{f}$ pù f apparaît n fois dans le membre de droite.
Trouver toutes les fonctions $\mathrm{f}: \mathbb{N}^{*} \rightarrow \mathbb{N}^{*}$ telles que

$$
f^{f(n)}(m)+m n=f(m) f(n)
$$

pour tous $\mathrm{m}, \mathrm{n} \in \mathbb{N}^{*}$.
 Prove that the answer is: f(n) = n + 1

```lean
open Finset
theorem DtrGoal (f : ℕ+ → ℕ+) : (∀ m n, f^[f n] m + m * n = f m * f n) ↔ ∀ n, f n = n + 1 := by
```

ℕ+ 迭代次数为 f n，目标为后继。

## V4M101 · F2210 · omni · 4888 字符

Let $p>2$ be a prime number. $\mathbb{F}_{p}[x]$ is defined as the set of all polynomials in $x$ with coefficients in $\mathbb{F}_{p}$ (the integers modulo $p$ with usual addition and subtraction), so that two polynomials are equal if and only if the coefficients of $x^{k}$ are equal in $\mathbb{F}_{p}$ for each nonnegative integer $k$. For example, $(x+2)(2 x+3)=2 x^{2}+2 x+1$ in $\mathbb{F}_{5}[x]$ because the corresponding coefficients are equal modulo 5 . Let $f, g \in \mathbb{F}_{p}[x]$. The pair $(f, g)$ is called compositional if $$f(g(x)) \equiv x^{p^{2}}-x$$ in $\mathbb{F}_{p}[x]$. Find, with proof, the number of compositional pairs (in terms of $p$ ).
 Prove that the answer is: 4 p(p-1)

```lean
open Fintype Set Real Ideal Polynomial
open scoped BigOperators
theorem DtrGoal {p : ℕ} (hp : Nat.Prime p) (hp1 : 2 < p) : {(f, g) : Polynomial (ZMod p) × Polynomial (ZMod p) | f.comp g = X ^ (p ^ 2) - X}.ncard = 4 * p * (p - 1) := by
```

p>2 的域上，多项式按系数判断复合相等，核对计数对象。

## V4M102 · F959 · olympid · 2530 字符

Déterminer tous les triplets d'entiers naturels $(a, b, c)$ tels que

$$
\mathrm{a}!+5^{\mathrm{b}}=7^{\mathrm{c}}
$$
 Prove that the answer is: (2,1,1),(3,0,1),(4,2,2)

```lean
open Nat
theorem DtrGoal  : {(a, b, c) : ℕ × ℕ × ℕ | a ! + 5 ^ b = 7 ^ c} = {(2, 1, 1), (3, 0, 1), (4, 2, 2)} := by
```

包含 0，核对阶乘指数与三组解。

## V4M103 · F4603 · olympid · 3357 字符

Soit $a_{0}, a_{1}, a_{2}, \ldots$ une suite d'entiers naturels non nuls, et soit $b_{0}, b_{1}, b_{2}, \ldots$ la suite telle que $b_{n}=\operatorname{PGCD}\left(a_{n}, a_{n+1}\right)$ pour tout entier $n \geqslant 0$. Est-il possible que tout entier naturel non nul soit égal à exactement un des termes $b_{0}, b_{1}, b_{2}, \ldots$ ?

```lean
open scoped BigOperators
theorem DtrGoal  : ∃ a b : ℕ → ℕ, (∀ n, a n > 0) ∧ (∀ n, b n = Nat.gcd (a n) (a (n + 1))) ∧ (∀ m > 0, ∃! n, b n = m) := by
```

正数列相邻 gcd 恰枚举正整数，存在性与原解方向一致。

## V4M104 · F4899 · olympid · 2594 字符

A sequence of real numbers $a_{0}, a_{1}, a_{2}, \ldots$ is defined by the formula  $$ a_{i+1}=\left\lfloor a_{i}\right\rfloor \cdot\left\langle a_{i}\right\rangle \quad \text { for } \quad i \geq 0 \text {; } $$  here $a_{0}$ is an arbitrary real number, $\left\lfloor a_{i}\right\rfloor$ denotes the greatest integer not exceeding $a_{i}$, and $\left\langle a_{i}\right\rangle=a_{i}-\left\lfloor a_{i}\right\rfloor$. Prove that $a_{i}=a_{i+2}$ for $i$ sufficiently large.  (Estonia)

```lean

theorem DtrGoal (a : ℕ → ℝ) (ha : ∀ i, a (i + 1) = ⌊a i⌋ * (a i - ⌊a i⌋)) : ∃ N, ∀ i, N ≤ i → a i = a (i + 2) := by
```

从 0 起，floor 与小数部分区分，结论为最终二步关系。

## V4M105 · F4756 · olympid · 2145 字符

6. Under the conditions $x_{1}, x_{2}>0, x_{1} y_{1}>z_{1}^{2}$, and $x_{2} y_{2}>z_{2}^{2}$, prove the inequality  $$ \frac{8}{\left(x_{1}+x_{2}\right)\left(y_{1}+y_{2}\right)-\left(z_{1}+z_{2}\right)^{2}} \leq \frac{1}{x_{1} y_{1}-z_{1}^{2}}+\frac{1}{x_{2} y_{2}-z_{2}^{2}} $$

```lean
open Real
theorem DtrGoal (x₁ x₂ y₁ y₂ z₁ z₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hxy₁ : x₁ * y₁ > z₁ ^ 2) (hxy₂ : x₂ * y₂ > z₂ ^ 2) : 8 / ((x₁ + x₂) * (y₁ + y₂) - (z₁ + z₂) ^ 2) ≤ 1 / (x₁ * y₁ - z₁ ^ 2) + 1 / (x₂ * y₂ - z₂ ^ 2) := by
```

两个正定条件与倒数分母。

## V4M106 · F3410 · omni · 2503 字符

Does there exist an integer such that its cube is equal to $3n^2 + 3n + 7,$ where $n$ is an integer.
 Prove that the answer is: \text{No}

```lean
open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
theorem DtrGoal (n : ℤ) : ¬∃ x, x^3 = 3*n^2+3*n+7 := by
```

ℤ 上立方方程的否定。

## V4M107 · F1382 · olympid · 2586 字符

Un ensemble E fini et non vide de réels strictement positifs est dit puissant lorsque, pour tous $a, b \in E$ distincts, l'un au moins des nombres $a^{b}$ et $b^{a}$ appartient aussi à $E$. Déterminer le nombre maximal d'éléments que peut contenir un ensemble puissant.
 Prove that the answer is: 4

```lean
open Real Set
open scoped BigOperators
theorem DtrGoal {E : Finset ℝ} (hE : ∀ x ∈ E, 0 < x) (hE1 : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ^ b ∈ E ∨ b ^ a ∈ E)) : E.card ≤ 4 := by
```

正实数幂封闭的择一条件，只断言 4 的上界，空集平凡。

## V4M108 · F4707 · olympid · 2501 字符

Determine all functions $f: \mathbb{R} \rightarrow \mathbb{R}$ that satisfy

$$
f(f(x)+y)+x f(y)=f(x y+y)+f(x)
$$

for all real numbers $x$ and $y$.
 Prove that the answer is: f(x)=x \text{ and } f(x)=0

```lean

theorem DtrGoal (f : ℝ → ℝ) : (∀ x y, f (f x + y) + x * f y = f (x * y + y) + f x) ↔ (∀ x, f x = x) ∨ (∀ x, f x = 0) := by
```

自变量为 xy+y，结论为恒等或零。

## V4M109 · F2932 · olympid · 2129 字符

Let $x, y$ and $z$ be positive real numbers such that $\sqrt{x}+\sqrt{y}+\sqrt{z}=1$. Prove that

$$
\frac{x^{2}+y z}{\sqrt{2 x^{2}(y+z)}}+\frac{y^{2}+z x}{\sqrt{2 y^{2}(z+x)}}+\frac{z^{2}+x y}{\sqrt{2 z^{2}(x+y)}} \geq 1
$$

```lean

theorem DtrGoal (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : Real.sqrt x + Real.sqrt y + Real.sqrt z = 1) : 1 ≤ (x^2 + y * z) / Real.sqrt (2 * x^2 * (y + z)) + (y^2 + z * x) / Real.sqrt (2 * y^2 * (z + x)) + (z^2 + x * y) / Real.sqrt (2 * z^2 * (x + y)) := by
```

根和为 1，三循环正实数。

## V4M111 · F3879 · omni · 4784 字符

Let $n \ge 3$ be an integer. Rowan and Colin play a game on an $n \times n$ grid of squares, where each square is colored either red or blue. Rowan is allowed to permute the rows of the grid, and Colin is allowed to permute the columns of the grid. A grid coloring is $orderly$ if:
no matter how Rowan permutes the rows of the coloring, Colin can then permute the columns to restore the original grid coloring; and
no matter how Colin permutes the column of the coloring, Rowan can then permute the rows to restore the original grid coloring;
In terms of $n$ , how many orderly colorings are there?
 Prove that the answer is: \[ 2 \cdot n! + 2 \]

```lean
open Finset
theorem DtrGoal {n : ℕ} (hn : 3 ≤ n) : {f : Fin n → Fin n → Bool | (∀ p : Equiv.Perm (Fin n), ∃ q : Equiv.Perm (Fin n), ∀ i j, f (p i) (q j) = f i j) ∧ (∀ q : Equiv.Perm (Fin n), ∃ p : Equiv.Perm (Fin n), ∀ i j, f (p i) (q j) = f i j)}.ncard = 2 * Nat.factorial n + 2 := by
```

n≥3，行列两个方向置换下的 Bool 计数。

## V4M112 · F5114 · olympid · 6256 字符

Determine all functions $f: \mathbb{R} \rightarrow \mathbb{R}$ that satisfy  $$ (f(a)-f(b))(f(b)-f(c))(f(c)-f(a))=f\left(a b^{2}+b c^{2}+c a^{2}\right)-f\left(a^{2} b+b^{2} c+c^{2} a\right) $$  for all real numbers $a, b, c$. Answer: $f(x)=\alpha x+\beta$ or $f(x)=\alpha x^{3}+\beta$ where $\alpha \in\{-1,0,1\}$ and $\beta \in \mathbb{R}$.
 Prove that the answer is: f(x)=\alpha x+\beta \text{ or } f(x)=\alpha x^{3}+\beta \text{ where } \alpha \in\{-1,0,1\} \text{ and } \beta \in \mathbb{R}

```lean

theorem DtrGoal (f : ℝ → ℝ) (h : ∀ a b c, (f a - f b) * (f b - f c) * (f c - f a) = f (a * b^2 + b * c^2 + c * a^2) - f (a^2 * b + b^2 * c + c^2 * a)) : (∃ α β, α ∈ ({0, 1, -1} : Set ℝ) ∧ ∀ x, f x = α * x + β) ∨ (∃ α β, α ∈ ({0, 1, -1} : Set ℝ) ∧ ∀ x, f x = α * x^3 + β) := by
```

循环差积，仿射及立方仅取必要方向。

## V4M113 · F4926 · olympid · 2099 字符

Let $a, b, c, d$ be four real numbers such that $a \geqslant b \geqslant c \geqslant d>0$ and $a+b+c+d=1$. Prove that  $$ (a+2 b+3 c+4 d) a^{a} b^{b} c^{c} d^{d}<1 $$  (Belgium)

```lean

theorem DtrGoal (a b c d : ℝ) (h₀ : 0 < d) (h₁ : d ≤ c) (h₂ : c ≤ b) (h₃ : b ≤ a) (h₄ : a + b + c + d = 1) : (a + 2 * b + 3 * c + 4 * d) * a ^ a * b ^ b * c ^ c * d ^ d < 1 := by
```

递减正数和 1，实幂上界为严格不等式。

## V4M114 · F3635 · olympid · 2728 字符

Zij $n \geq 2$ een geheel getal. Zij $a$ het grootste positieve gehele getal waarvoor geldt $2^{a} \mid 5^{n}-3^{n}$. Zij $b$ het grootste positieve gehele getal waarvoor geldt $2^{b} \leq n$. Bewijs dat $a \leq b+3$.

```lean
open Nat
theorem DtrGoal {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) (ha : IsGreatest {x : ℕ | 0 < x ∧ 2^x ∣ 5^n - 3^n} a) (hb : IsGreatest {x : ℕ | 0 < x ∧ 2^x ≤ n} b) : a ≤ b + 3 := by
```

n≥2，比较二进指数的两个最大值，差为正。

## V4M115 · F3650 · olympid · 2138 字符

Soit $a_{1}, a_{2}, \ldots, a_{2 n}$ des réels tels que $a_{1}+a_{2}+\cdots+a_{2 n}=0$.
Prouver qu'il existe au moins $2 n-1$ couples $\left(a_{i}, a_{j}\right)$ avec $i<j$ tels que $a_{i}+a_{j} \geqslant 0$.

```lean
open Finset Real
theorem DtrGoal (n : ℕ) (A : Fin (2 * n) → ℝ) (hsum : ∑ i : Fin (2 * n), A i = 0) : {p : Fin (2 * n) × Fin (2 * n) | p.1 < p.2 ∧ A p.1 + A p.2 ≥ 0}.ncard ≥ 2 * n - 1 := by
```

2n 项和为 0，按指标 i<j 对非负和计数。

## V4M116 · F1348 · olympid · 4539 字符

Let $\mathbb{R}^{+}=(0, \infty)$ be the set of all positive real numbers. Find all functions $f: \mathbb{R}^{+} \rightarrow \mathbb{R}^{+}$ and polynomials $P(x)$ with non-negative real coefficients such that $P(0)=0$ which satisfy the equality

$$
f(f(x)+P(y))=f(x-y)+2 y
$$

for all real numbers $x>y>0$.
 Prove that the answer is: f(x)=x \text{ and } P(y)=y

```lean
open Polynomial
theorem DtrGoal {f : ℝ → ℝ} (hf : ∀ x > 0, f x > 0) (P : ℝ[X]) (hP : ∀ n, P.coeff n ≥ 0) (hP0 : P.eval 0 = 0) (h : ∀ x y, 0 < y → y < x → f (f x + P.eval y) = f (x - y) + 2 * y) : (∀ x > 0, f x = x) ∧ (∀ y > 0, P.eval y = y) := by
```

正半轴，非负系数、零常数项，x>y>0，仅必要方向。

## V4M117 · F2605 · omni · 1955 字符

Does there exist a real $3\times 3$ matrix $A$ such that $\text{tr}(A)=0$ and $A^2+A^t=I?$ ($\text{tr}(A)$ denotes the trace of $A,\ A^t$ the transpose of $A,$ and $I$ is the identity matrix.)
 Prove that the answer is: \text{No}

```lean
open Matrix Real
theorem DtrGoal  : ¬∃ (A : Matrix (Fin 3) (Fin 3) ℝ), (trace A = 0) ∧ (A ^ 2 + Aᵀ = 1) := by
```

三阶实矩阵迹零，转置关系的非存在性。

## V4M118 · F3425 · omni · 2144 字符

Find all real number $\alpha,$ such that for any positive integer $n,$
$$\lfloor\alpha\rfloor +\lfloor 2\alpha\rfloor +\cdots +\lfloor n\alpha\rfloor$$
is a multiple of $n.$

[i]
 Prove that the answer is: $\text{ All even integers satisfy the condition of the problem and no other real number α does so. }$

```lean
open Real
theorem DtrGoal (α : ℝ) : (∀ n : ℕ, 0 < n → ∃ k : ℤ, ∑ i ∈ Finset.Icc 1 n, ⌊i * α⌋ = k * n) ↔ ∃ m : ℤ, α = 2 * m := by
```

floor 和与整倍数，偶整数条件为双向。

## V4M119 · F2216 · omni · 1956 字符

Determine the number of triples $0 \leq k, m, n \leq 100$ of integers such that $$ 2^{m} n-2^{n} m=2^{k} $$
 Prove that the answer is: 22

```lean

theorem DtrGoal  : Set.ncard {t : (Fin 3 → ℕ) | t 0 ≤ 100 ∧ t 1 ≤ 100 ∧ t 2 ≤ 100 ∧ 2^(t 1)*(t 2)-2^(t 2)*(t 1)=2^(t 0)} = 22 := by
```

Fin 3 三指标各取 0..100，右侧严格正故 Nat 减法安全，独立枚举得 22。

## V4M120 · F1011 · olympid · 8310 字符

Find all functions $f: \mathbb{Z} \rightarrow \mathbb{Z}$ such that  $$ n^{2}+4 f(n)=f(f(n))^{2} $$  for all $n \in \mathbb{Z}$. (United Kingdom) Answer. The possibilities are:  - $f(n)=n+1$ for all $n$; - or, for some $a \geqslant 1, \quad f(n)= \begin{cases}n+1, & n>-a, \\ -n+1, & n \leqslant-a ;\end{cases}$ - or $f(n)= \begin{cases}n+1, & n>0, \\ 0, & n=0, \\ -n+1, & n<0 .\end{cases}$

```lean

theorem DtrGoal  : {f : ℤ → ℤ | ∀ n, n ^ 2 + 4 * f n = f (f n) ^ 2} = {f | ∀ n, f n = n + 1} ∪ {f | ∃ a ≥ 1, ∀ n, f n = if n > -a then n + 1 else (-n + 1)} ∪ {f | ∀ n, f n = if n > 0 then n + 1 else (if n = 0 then 0 else (-n + 1))} := by
```

ℤ 上平方迭代，核对三类分段函数、阈值和 0。

## 近似复核：共同模板但方程或目标不同（详见私有映射）

F3887 / F4770 (old_nearest) 0.7400

T21 / F3762 (old_nearest) 0.7647

T110 / H01 (old_nearest) 0.7899

T198 / T9 (internal_nearest) 0.8778

T126 / F4580 (old_nearest) 0.7081

F4729 / F1846 (old_nearest) 0.7531

T90 / T83 (internal_nearest) 0.8485

F3147 / F4770 (old_nearest) 0.7586

F3158 / H24 (old_nearest) 0.7438

F3158 / F3147 (internal_nearest) 0.8031

F2845 / F2835 (old_nearest) 0.7152

F5067 / F4770 (old_nearest) 0.7333

F5067 / F3887 (internal_nearest) 0.7021

F995 / F3750 (old_nearest) 0.7391

F995 / F3887 (internal_nearest) 0.7158

F4707 / F4770 (old_nearest) 0.7358

F4707 / F3158 (internal_nearest) 0.8034
