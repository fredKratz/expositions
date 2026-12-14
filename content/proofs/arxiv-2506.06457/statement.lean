import Mathlib

/-!
# Heuristics for (ir)reducibility of $p$-rank strata of the moduli space of hyperelliptic curves

Source: https://arxiv.org/abs/2506.06457
Credit: @myonlinecode1988

Conjecture A of the paper (restated in its Section 4 as the main conjecture):
"For $g \geq 3$ and $p \geq 3$, the non-ordinary locus $\mathcal{H}_g^{g-1}$ is geometrically
irreducible."

Here $\mathcal{H}_g^{g-1}$ is the locus of smooth hyperelliptic curves of genus $g$ over
$\overline{\mathbb{F}}_p$ with $p$-rank at most $g-1$.

Encoding.
* Every hyperelliptic curve of genus $g$ over $k = \overline{\mathbb{F}}_p$ has a model
  $y^2 = f(x)$ with $f$ separable of degree $2g+1$ or $2g+2$ (Section 2.1 of the paper).
  These $f$ form the open set $U_g$ of $\mathbb{A}^{2g+3}(k)$ (coefficient vectors) where the
  binary form of degree $2g+2$ attached to $f$ has distinct roots on $\mathbb{P}^1$.
* $\mathcal{H}_g$ is the quotient of $U_g$ by the connected group of changes of variables
  $(x, y) \mapsto ((ax+b)/(cx+d), ey/(cx+d)^{g+1})$ (Section 2.1 of the paper). The quotient
  map is open and surjective, with irreducible fibres (orbits of a connected group), and the
  $p$-rank is an isomorphism invariant.
  Hence $\mathcal{H}_g^{g-1}$ is irreducible over $k$ if and only if its preimage in $U_g$
  is irreducible in the Zariski topology of $k^{2g+3}$.
* The $p$-rank of $y^2 = f(x)$ is the rank of $A A^{\sigma} \cdots A^{\sigma^{g-1}}$, where
  $A = (c_{jp-i})_{1 \le i,j \le g}$ is the Hasse-Witt matrix of Yui, with
  $f(x)^{(p-1)/2} = \sum_m c_m x^m$ ($c_m = 0$ for $m < 0$), and $A^{\sigma} = (a_{i,j}^p)$
  (Section 2.2 of the paper: Oda, Yui, Achter-Howe).
* A subset $S$ of $k^n$ is Zariski irreducible if and only if its Zariski closure is
  irreducible, if and only if its vanishing ideal in $k[x_1, \dots, x_n]$ is a prime ideal
  (this also forces $S$ to be nonempty). The locus need not be closed: as for any subspace,
  irreducibility of $S$ is the same as irreducibility of its closure.
-/

namespace OMA.S_arxiv_2506_06457

open Polynomial

/-- The polynomial $\sum_i c_i x^i$ with coefficient vector `c`. -/
noncomputable def polyOfCoeffs {k : Type*} [Field k] {n : ℕ} (c : Fin n → k) : k[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- Yui's Hasse-Witt matrix of $y^2 = f(x)$ in genus $g$, characteristic $p$:
the entry in row $i$, column $j$ ($1 \le i, j \le g$) is the coefficient $c_{jp-i}$ of
$x^{jp-i}$ in $f(x)^{(p-1)/2}$, and $c_m = 0$ for $m < 0$.
Lean indices are shifted by one: row `i` and column `j` stand for $i+1$ and $j+1$. -/
noncomputable def hasseWittMatrix {k : Type*} [Field k] (p g : ℕ) (f : k[X]) :
    Matrix (Fin g) (Fin g) k :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p then
      (f ^ ((p - 1) / 2)).coeff (((j : ℕ) + 1) * p - ((i : ℕ) + 1))
    else 0

/-- The semilinear power `semilinearPower p A n` $= A A^{\sigma} \cdots A^{\sigma^{n-1}}$,
where $A^{\sigma^m}$ raises every entry of $A$ to the power $p^m$. -/
def semilinearPower {k : Type*} [Field k] (p : ℕ) {g : ℕ} (A : Matrix (Fin g) (Fin g) k) :
    ℕ → Matrix (Fin g) (Fin g) k
  | 0 => 1
  | n + 1 => semilinearPower p A n * A.map fun a => a ^ (p ^ n)

/-- The $p$-rank of the genus $g$ hyperelliptic curve $y^2 = f(x)$: the rank of the
$g$-th semilinear power $A^{(g)} = A A^{\sigma} \cdots A^{\sigma^{g-1}}$ of its
Hasse-Witt matrix $A$ (Oda). -/
noncomputable def pRank {k : Type*} [Field k] (p g : ℕ) (f : k[X]) : ℕ :=
  (semilinearPower p (hasseWittMatrix p g f) g).rank

/-- The preimage of the non-ordinary locus $\mathcal{H}_g^{g-1}$ in the space of coefficient
vectors $(c_0, \dots, c_{2g+2}) \in \overline{\mathbb{F}}_p^{2g+3}$: the polynomial
$f = \sum_i c_i x^i$ has degree $2g+1$ or $2g+2$ and is separable, so $y^2 = f(x)$ is a smooth
hyperelliptic curve of genus $g$, and this curve has $p$-rank at most $g - 1$. -/
def nonOrdinaryLocus (p : ℕ) [Fact p.Prime] (g : ℕ) :
    Set (Fin (2 * g + 3) → AlgebraicClosure (ZMod p)) :=
  {c | 2 * g + 1 ≤ (polyOfCoeffs c).natDegree ∧ (polyOfCoeffs c).Separable ∧
    pRank p g (polyOfCoeffs c) ≤ g - 1}

/-- Conjecture A of arXiv:2506.06457: for every prime $p \geq 3$ and every $g \geq 3$, the
non-ordinary locus $\mathcal{H}_g^{g-1}$ is geometrically irreducible, i.e. its preimage in
$\overline{\mathbb{F}}_p^{2g+3}$ is Zariski irreducible: its vanishing ideal is prime. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ g : ℕ, 3 ≤ g →
      (MvPolynomial.vanishingIdeal (AlgebraicClosure (ZMod p)) (nonOrdinaryLocus p g)).IsPrime := by
  sorry

end OMA.S_arxiv_2506_06457
