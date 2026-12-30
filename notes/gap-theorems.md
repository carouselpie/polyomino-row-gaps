# Polyominoes counted by row gaps

Draft proofs. Status of each claim is marked: **Proved** (full argument below), **Computed exactly** (an exact program run, following a proved construction, with no fitting), or **Open**.

## Definitions

- A **polyomino** is a nonempty finite set of cells of the square grid, connected through shared edges, counted up to translation ("fixed" polyominoes).
- A **bar** is a maximal run of consecutive cells in one row.
- The number of **gaps** of a polyomino is (number of bars) − (number of rows). A row with b bars has b − 1 gaps.
- A **gapped row** is a row with at least 2 bars. A **stack** is a sequence of consecutive rows that each have exactly one bar.
- A **hole** is a bounded component of the empty cells, where empty cells that touch at a side **or a corner** count as joined. With this convention, contacts between bars in neighboring rows = (rows − 1) + gaps + holes. If empty cells were joined only through sides, this would fail, first at 7 cells (a ring of 8 cells with one corner removed).
- Lₖ(x) = Σₙ (number of polyominoes with n cells and k gaps) xⁿ.
- D(x) = 1 − 5x + 7x² − 4x³. Its roots are ρ ≈ 0.311957 and a complex pair of modulus ≈ 0.8952. Write λ₀ = 1/ρ ≈ 3.205569.

## Lemma 1 (crossing). Proved.

Two cells in different rows can only be joined by a path that crosses every horizontal line between them, and a path crosses the line between rows r and r + 1 only through two vertically adjacent cells. So the polyomino is connected only if every pair of consecutive rows touches. Consequently, if a run of consecutive rows each have one bar, consecutive bars in the run must overlap in at least one column.

## Lemma 2 (stacks). Proved.

Let F_c(x) be the generating function of stacks, by number of cells, whose **last** row has c cells, counted up to horizontal translation. A bar of length c can be placed against a bar of length b in exactly b + c − 1 overlapping positions, so

  F_c = xᶜ (1 + Σ_b F_b (b + c − 1)) = xᶜ ((α − β) + β c),

where β = T := Σ F_b and α = 1 + U, U := Σ b F_b. Summing over c gives two linear equations, whose solution is

- T = x(1 − x)³ / D (Temperley's generating function),
- U = x(1 − 2x + 2x²) / D,
- α − β = (1 − x)²(1 − 3x + x²) / D,  β = x(1 − x)³ / D.

**Middle stacks.** Stacks of at least 2 rows with top row a and bottom row c have generating function

  xᵃ xᶜ (K₀₀ + K₁₀ a + K₀₁ c + K₁₁ a c),

where (solving the analogous linear system, with a carried as a parameter)

- K₀₀ = −(1 − x)(1 − 4x + 2x² − x³) / D  (negative on its own; the full weight is a positive series)
- K₁₀ = K₀₁ = (1 − x)²(1 − 3x + x²) / D
- K₁₁ = x(1 − x)³ / D

**Every stack weight has denominator D to the first power exactly.** (Checked symbolically in `stackden.py`.)

## Theorem 1 (one gap). Proved.

  L₁(x) = x⁵ (2 + 3x³ − 4x⁴ + x⁵ + 2x⁶ − 7x⁷ + 4x⁸ + x⁹) / ((1 − x²)³ D²)

The coefficients are 2, 20, 128, 659, 2988, 12505, 49626, 189840, …

**Proof.**

1. **Decomposition.** A 1-gap polyomino has exactly one gapped row: left bar a, gap g ≥ 1, right bar b. By Lemma 1, the rows above form a (possibly empty) stack, and so do the rows below. This decomposition is unique.
2. **Placements.** A neighboring bar of length c touches the left bar in a + c − 1 positions, the right bar in b + c − 1 positions, and both bars in max(c − g − 1, 0) positions, independently of a and b.
3. **Connectivity.** The shape is connected if and only if each non-empty stack touches some bar, and at least one stack touches both bars. Only the neighboring rows can join the two bars of the gapped row (Lemma 1).
4. **Pair count.** Let Aᵤ be the number of upper stacks touching some bar (the empty stack counts as 1), and Bᵤ the number touching both. Define A_d and B_d the same way for lower stacks. The valid pairs number Bᵤ A_d + (Aᵤ − Bᵤ) B_d.
5. **Summing.** With Lemma 2, the bridging weight for gap g is H_g = Σ_c F_c max(c − g − 1, 0) = xᵍ (P + Q g) for explicit rational P and Q. The sums over g ≥ 1 and over a + b = w are geometric. Carrying them out gives the formula.

The algebra in step 5 is checked symbolically in `proof1gap.py`, which also compares the series with brute force for n ≤ 12 and n = 20. The Lean theorem `L1_coeffs` confirms every coefficient for n ≤ 20.

The factor (1 + x)³ comes only from H_g², the configurations where both stacks bridge the gap. These are exactly the 1-gap polyominoes with a hole. The factor (1 − x)³ appears in both parts:

- with a hole: x⁸ (1 + 2x + x² + 2x³ + 3x⁴ + x⁶) / ((1 − x²)³ D²)
- without a hole: 2x⁵ (1 + x²)(1 − x + x²)(1 − 2x + 2x²) / ((1 − x)³ D²)

## Theorem 2 (every number of gaps). Proved. Parts (a) and (b) are machine-checked in Lean.

For every k ≥ 0:

- (a) Lₖ(x) is a rational function.
- (b) Its denominator divides D^(k+1) · Π_m (1 − xᵐ)^(e_m), with 1 ≤ m ≤ 2k + 1 and finite exponents e_m. (Theorem 3 sharpens this to m ≤ k + 1.) So its only poles are ρ, the two other roots of D, and roots of unity.
- (c) At x = ρ, Lₖ has a pole of order **exactly** k + 1.
- (d) Consequently, (number of k-gap polyominoes with n cells) = cₖ nᵏ λ₀ⁿ (1 + O(1/n)), with cₖ > 0.

**Proof.** For k = 0 there is no gapped row, the polyomino is a single stack, and L₀ = T, so all four claims follow from Lemma 2. Assume k ≥ 1 from here on.

*Step 1: Grammar.*

1. List the gapped rows top to bottom. They carry gap counts (g₁, …, g_m) with Σ gᵢ = k, so m ≤ k.
2. Between consecutive gapped rows there are 0, 1, or ≥ 2 single-bar rows. The rows above the first gapped row form the up stack; the rows below the last form the down stack. Either may be empty.
3. Cut at every run of ≥ 2 single-bar rows, a **middle stack**. A middle stack's top row is kept with the segment above it, and its bottom row with the segment below. Each resulting piece is a **segment**.
4. This decomposition is unique, and there are finitely many production types: the compositions of k times {0, 1, ≥2}^(m−1) times the presence or absence of each end stack.

*Step 2: Connectivity factorizes.*

The polyomino is connected **iff every segment and every stack is connected.** Each piece is an interval of rows whose inner ends are single bars, so a path that leaves a piece must come back through the same bar and can be shortened along it. The full argument is step 1 of Proposition B.

*Step 3: Segments have only root-of-unity poles.*

1. A segment is counted by a column-by-column automaton whose state is (the phase of each row, the partition of open bars into joined groups). Proposition A defines it and proves that it counts each segment exactly once.
2. Phases never decrease. If no phase changes, the column is forced (exactly the rows inside a bar are filled), and the partition can only merge. So every transition either strictly increases (Σ phases, −#groups) or is a self-loop.
3. Hence the state graph has no cycles except self-loops, and its generating function is a finite sum of products of 1/(1 − xᵐ)^j. Here m is the number of cells in a repeated column, and j ≤ 3: tracking one row's length means differentiating once, and a segment can have the lengths of both its top and bottom row tracked. The value 3 does occur (see the end of Proposition A).
4. This was checked by computer on every reachable state of every automaton used for k = 3, with no limit on size: 48 segment shapes, 45,464 states, 1,211,800 transitions, no backward edge, self-loop columns of 1 to 7 cells (`scccheck_full.py`). The earlier `scccheck.py` follows only states reached within 12 cells. Its count of 1,852,379 includes 1,422,652 attempted moves that the rules forbid, leaving 429,727 real transitions.

*Step 4: Assembly.*

1. Each production's generating function is a sum of products: segment generating functions (Step 3) times stack weights (Lemma 2). Each shared row's length is tracked to at most first order, so the weights' linear terms in a and c are used exactly.
2. Each stack contributes one factor 1/D, and tracking lengths adds no more (Proposition B). So (a) and (b) follow.
3. The number of stacks is (#middle stacks) + (#end stacks) ≤ (m − 1) + 2 ≤ k + 1. Equality holds exactly for the productions with m = k: every gapped row has exactly one gap, every separation is ≥ 2 rows, and both end stacks are present.

*Step 5: The pole order is exactly k + 1.*

1. All series involved have nonnegative coefficients, so the coefficient of (1 − x/ρ)^−(k+1) in each production is a limit of nonnegative quantities. Contributions cannot cancel.
2. Fix one valid choice of all segments in a maximal production. One exists: for every segment take the 3-row shape with a 3-cell bar above and below a row of two single cells with a 1-cell gap. What remains is a product of k + 1 stack generating functions with fixed end lengths.
3. Each of these has growth rate exactly λ₀: it is at most the number of all stacks, and adding fixed rows of the right lengths on top and bottom injects all stacks into it. So each has a simple pole at ρ with a positive coefficient.
4. Their product has a pole of order k + 1 with a positive coefficient. This proves (c).
5. (d) follows by partial fractions: ρ is the unique pole of smallest modulus, since the other roots of D have modulus 0.8952 and the roots of unity have modulus 1. ∎

### Proposition A (segments are counted exactly once, with only root-of-unity poles). Proved.

**Setting.** Fix R ≥ 1 rows and numbers b₁, …, b_R ≥ 1. A *segment of shape b* is a connected set σ of cells in rows 1, …, R in which row r has exactly b_r bars, counted up to horizontal translation. Let |σ| be its number of cells, and ℓ_top(σ), ℓ_bot(σ) the number of cells in rows 1 and R. Put

  W_b(x, u, v) = Σ_σ x^|σ| u^(ℓ_top) v^(ℓ_bot).

**Claim.** (i) W_b is counted by the automaton below, each segment exactly once. (ii) For i, j ∈ {0, 1}, the moment series M_b^(i,j)(x) = Σ_σ x^|σ| ℓ_topⁱ ℓ_botʲ is a finite sum of terms x^s / Π_t (1 − x^(m_t))^(e_t) with integer coefficients, where 1 ≤ m_t ≤ R and 1 ≤ e_t ≤ 1 + i + j ≤ 3.

**The automaton.** It reads a segment column by column from the left. A state is a pair (p, π):

- p = (p₁, …, p_R) with 0 ≤ p_r ≤ 2b_r. The *phase* p_r = 2i means that i bars of row r are finished and the current column is empty in row r. The phase p_r = 2i + 1 means that the current column lies in bar i + 1 of row r. Row r is *open* if p_r is odd.
- π is a partition of the set O of open rows.

The start state is p = 0 with the empty partition. A move chooses a nonempty set B of rows, the filled cells of the next column. It does the following.

1. *Phases.* If r is open and r ∈ B, or r is not open and r ∉ B, then p_r stays the same. Otherwise p_r increases by 1. The move is forbidden if this would make p_r = 2b_r + 1.
2. *No group is left behind.* The move is forbidden if some block of π contains no row of B.
3. *New partition.* The new open rows are exactly the rows of B. The new partition of B is the finest one in which r and s are together whenever they were in the same block of π, and r and r + 1 are together whenever both are in B.

A state is accepting if every p_r ≥ 2b_r − 1 and π has exactly one block. The weight of a move is x^|B|, times u if 1 ∈ B, times v if R ∈ B.

**Proof of (i).**

*Invariant.* Suppose the moves B₁, …, B_j are allowed, and let S_j be the set of cells they fill in columns 1, …, j. Then:

- (a) the open rows are exactly the rows filled in column j, and the phases record the bars begun and finished so far;
- (b) every connected component of S_j has a cell in column j;
- (c) two cells of column j are in the same block of π if and only if they are connected inside S_j.

For j = 1, S₁ is one column, and all three are immediate. Assume them for j. Part (a) for j + 1 is rule 1. The only adjacencies between S_j and column j + 1 are between (r, j) and (r, j + 1) with r ∈ B_{j+1} open. By (b), (c) and rule 2, each component of S_j contains some (r, j) with r ∈ B_{j+1}, so it is joined to column j + 1. This gives (b). For (c), take a path in S_{j+1} between two cells of column j + 1. It splits into vertical steps inside column j + 1 and excursions into S_j. An excursion leaves column j + 1 in some row r and returns in some row s, and (r, j) and (s, j) are then connected in S_j, so r and s are in the same block of π. Hence the two cells are together under rule 3. Conversely, each pair joined by rule 3 is clearly connected in S_{j+1}.

*From a segment to a path.* Let σ be a segment. A connected set has no empty column between two nonempty ones, so after translation its nonempty columns are 1, …, w, and this fixes the translation. Let B_j be the rows filled in column j. No move breaks rule 1, because row r has only b_r bars. Suppose a move broke rule 2 at step j + 1. Then some component C of S_j has no cell in column j next to a cell of column j + 1. The only cells outside S_j that can touch S_j lie in column j + 1, so C would be a whole component of σ. That contradicts connectedness, since column j + 1 is nonempty. After column w, every bar has begun, so p_r ≥ 2b_r − 1, and by (c) there is one block. So the path is accepting.

*From a path to a segment.* Let B₁, …, B_w be an accepting path. In the set S_w, row r has exactly b_r bars by (a), and S_w is connected by (b), (c) and the single block.

The set B_j is the j-th column, so these two maps are inverse to each other. Every segment therefore corresponds to exactly one accepting path, and the weight of the path is x^|σ| u^(ℓ_top) v^(ℓ_bot). ∎

**Proof of (ii).**

*Only self-loops.* Phases never decrease. If a move changes no phase, then B = O, and rule 3 can only merge blocks. So a move either increases Σ p_r, or keeps all phases and lowers the number of blocks, or returns to the same state. Hence the state graph has no cycle except self-loops, and the only possible self-loop at a state is the move B = O. There is no self-loop at the start state, where O is empty. A move between two different states is determined by its target, since B is the set of open rows there.

*The sum over paths.* So every accepting path follows one of finitely many loop-free chains of states and repeats some of the self-loops. Summing over the repetitions, W_b is a finite sum, over chains, of

  (a monomial in x, u, v) × Π_t 1 / (1 − x^(m_t) u^(ε_t) v^(δ_t)).

Here t runs over the states of the chain with a self-loop, m_t = |O| is between 1 and R, and ε_t, δ_t ∈ {0, 1} say whether rows 1 and R are open.

*The moments.* M_b^(i,j) is obtained by applying (u ∂/∂u)ⁱ (v ∂/∂v)ʲ and then setting u = v = 1. Differentiating a monomial gives a multiple of it. Differentiating 1 / (1 − xᵐ u^ε v^δ) raises its exponent by 1 and multiplies by a monomial. So across the whole product the exponents rise by at most i + j ≤ 2 in total, and each starts at 1. ∎

*The bound 3 is attained.* Take shape (1, 2, 1) with two single cells separated by g empty cells in the middle row, and bars of length g + 2 exactly above and below. The gap columns repeat one self-loop with m = 2, and tracking both lengths gives Σ_g (g + 2)² x^(2g + 6), whose denominator in lowest terms is (1 − x²)³.

### Proposition B (length tracking never raises the power of D). Proved.

**Stack weights with the shared rows removed.** A stack is always attached to a segment by a shared row, and the cells of that row are counted in the segment. So define, with the cells of the shared rows left out:

- Φ_c = F_c / xᶜ, for an end stack whose shared row has c cells (for a stack below the segment, by reflection);
- Ψ_{a,c}, for a middle stack of at least 2 rows with top row a and bottom row c, both shared.

By Lemma 2,

  Φ_c = (α − β) + β c,  Ψ_{a,c} = K₀₀ + K₁₀ a + K₀₁ c + K₁₁ a c,

and **every one of these coefficients is a polynomial with integer coefficients divided by D, and does not depend on a or c.**

For Ψ this follows from the recurrence Ψ_{a,c} = (a + c − 1) + Σ_{b ≥ 1} x^b Ψ_{a,b} (b + c − 1), where b is the row above the bottom one. Because b ≥ 1, the recurrence determines all coefficients of the power series Ψ_{a,c} one after another, so it has only one solution. The right side has the form q − p + p c, with p = 1 + Σ_b x^b Ψ_{a,b} and q = a + Σ_b b x^b Ψ_{a,b}. The stated K's solve the resulting two equations (Lean: `middle_system`).

**Types.** Let k ≥ 1. The *type* of a k-gap polyomino records the bar counts of its gapped rows from top to bottom, whether there are 0, 1 or at least 2 single-bar rows between consecutive gapped rows, and whether there are rows above the first and below the last gapped row. There are finitely many types. The type fixes the number q of middle stacks and the shapes b⁽⁰⁾, …, b⁽q⁾ of the segments. Let N be the total number of stacks: q plus the number of nonempty end stacks.

**Claim.** The generating function L_τ of the polyominoes of type τ is D^(−N) times a finite sum of terms x^s / Π_t (1 − x^(m_t))^(e_t) with integer coefficients and 1 ≤ m_t ≤ 2k + 1.

**Proof.**

1. *Cutting is a bijection.* Cut a polyomino S of type τ into its segments and stacks. Each piece is the part of S in an interval I of consecutive rows. Each end of I is either an end of S or a row with a single bar. **Each piece is connected.** Take a path in S between two cells of the piece. If the path leaves I, it leaves from an end row of I and next returns to I in that same row, because it changes row one step at a time. That row is a single bar, so the excursion can be replaced by a walk along the bar. After doing this for every excursion, the path stays in the piece. Conversely, take connected segments and stacks of the right shapes in which the shared rows have equal lengths. Gluing them along the shared bars can be done in exactly one way, and the result is connected, because consecutive pieces have cells in common. It has type τ. The two operations are inverse to each other. A middle stack has at least 2 rows, so its two shared rows are different.

2. *Product formula.* Counting shared rows in the segments, step 1 gives

  L_τ = Σ x^(|σ₀| + … + |σ_q|) · Φ(ℓ_top(σ₀)) · Π_{i=1}^{q} Ψ(ℓ_bot(σ_{i−1}), ℓ_top(σ_i)) · Φ(ℓ_bot(σ_q)),

  summed over all tuples of segments of shapes b⁽⁰⁾, …, b⁽q⁾. A factor Φ is replaced by 1 if that end stack is empty. For each n, only finitely many tuples have at most n cells, and D has constant term 1, so this is an identity of formal power series with integer coefficients.

3. *Each length appears once.* Each shared row belongs to exactly one stack, so its length appears in exactly one factor Φ or Ψ, and with degree at most 1. Expand the product. The coefficients of Φ and Ψ do not depend on the segments, so they come out of the sum. What is left splits into one independent sum per segment, and

  L_τ = Σ_{finite} (one coefficient from each stack) × Π_{i=0}^{q} M_{b⁽ⁱ⁾}^(e_i, f_i)(x),  with e_i, f_i ∈ {0, 1}.

4. *Counting factors of D.* There are N stack coefficients in each term, each an integer polynomial divided by D. The moment series M contain no D, by Proposition A. The differentiation that produces the moments acts on u and v inside W_b, before any stack weight is multiplied in, so it never acts on 1/D. So each term has exactly N factors 1/D before cancellation, however many lengths are tracked.

5. *The range of m.* A segment has at most k gapped rows, k − 1 single rows between them, and 2 shared rows, so R ≤ 2k + 1. ∎

**Consequence.** If there are h gapped rows, then h ≤ k and q ≤ h − 1, so N ≤ q + 2 ≤ h + 1 ≤ k + 1. Adding up the finitely many types proves (a) and (b) of Theorem 2, with the range of m from step 5.

**Check by computer.** `exact_gf.py` implements Propositions A and B literally. Its automaton agrees with direct enumeration of segments by width, cells and both row lengths, for ten shapes with up to 5 rows (`exact_gf.py test`). Its exact L₁ is the formula of Theorem 1.

## Theorem 3 (no single D-finite formula for all k). Proved. Machine-checked in Lean.

Put G(x, y) = Σ_{k≥0} Lₖ(x) yᵏ, the generating function of all polyominoes by cells and gaps.

- (a) For every k ≥ 0, the roots of unity that are poles of Lₖ all have order at most k + 1. So in Theorem 2 (b) the product needs only 1 ≤ m ≤ k + 1.
- (b) For every k ≥ 1, Lₖ has a pole of order **exactly 3** at every primitive (k + 1)-th root of unity.
- (c) G is not D-finite in y: it satisfies no equation Σ_j Q_j(x, y) ∂ʲG/∂yʲ = 0 with polynomials Q_j that are not all 0. In particular G is not rational, not algebraic, and not D-finite in the two variables x, y.

This says nothing about y = 1. Whether the plain count of all polyominoes, G(x, 1), is D-finite stays open.

The idea that ever-new roots of unity in the denominators rule out D-finiteness is due to Rechnitzer, who used it for self-avoiding polygons and directed bond animals (*Haruspicy 2* and *3*, J. Combin. Theory Ser. A 113, 2006), with polygons counted by horizontal and vertical steps. The paper must cite this.

### Step 1: only orders up to k + 1

Let b be a segment shape with g gaps in total (Proposition A). **Claim:** a root of unity that is a pole of a moment M_b^(i,j) has order at most g + 1.

1. *Polyhedra.* Describe a segment by the first column s_B and last column e_B of every bar B, up to a common shift. The conditions are s_B ≤ e_B, and e_B + 2 ≤ s_B′ for consecutive bars B, B′ of a row. Bars B and C in neighboring rows touch iff s_B ≤ e_C and s_C ≤ e_B. The segment is connected iff the graph of touching pairs is connected.
2. By inclusion–exclusion, [connected] = Σ_E c_E Π_{e∈E} [e touches], where c_E = Σ_{E′⊆E} (−1)^|E∖E′| [E′ connects all bars]. So c_E ≠ 0 only if E connects all bars. For such E, the configurations in which all pairs of E touch are the integer points of a polyhedron P_E given by inequalities between two coordinates each.
3. The number of cells is Σ_B (e_B − s_B + 1). It is ≥ 0 on the recession cone of P_E, and 0 only at the origin: if every s_B = e_B, the pairs in E force all coordinates to be equal. So the sum over P_E of x^cells times a polynomial in the coordinates is a rational function whose denominator is a product of factors 1 − x^f(v), where v runs over the extremal rays of the cone and f(v) is the number of cells added by v (Stanley, *Enumerative Combinatorics 1*, section 4.5).
4. *Rays.* The cone is defined by inequalities u ≤ v between coordinates, so each extremal ray is the 0/1 vector of a set M of coordinates that move while the complement S stands still, with both nonempty. Call two coordinates linked if one of the defining inequalities compares them. On an extremal ray, S and M are each connected through links, since otherwise the vector is a sum of two others that are not multiples of it.
5. In each row, from left to right, there are p bars that stand still, then s ∈ {0, 1} bars that are stretched (first column in S, last column in M), then q bars that move. So f(v) is the number of rows with s = 1. The row has p + q + s − 1 gaps.
6. Let I be the set of rows that meet both S and M. Links join only equal or neighboring rows, so the rows meeting S form an interval, and so do those meeting M. I is nonempty: otherwise some pair of E joins a bar in S to a bar in M, and one of its two inequalities fails for v. So I is an interval, and every row with s = 1 is in I.
7. If rows r and r + 1 are both in I, then S has a link between them. It is one of the inequalities of a touching pair, s_B ≤ e_C with both in S, so C stands still. Hence p_r + p_{r+1} ≥ 1. In the same way q_r + q_{r+1} ≥ 1.
8. For r in I, let the *excess* be (gaps of row r) − s_r = p_r + q_r − 1. It is −1 exactly for the rows with p = q = 0, which are single stretched bars; call them **Z rows**. By 7, a row of I next to a Z row has p, q ≥ 1, so excess ≥ 1. Between two consecutive Z rows of I there is therefore at least one row of excess ≥ 1, and no other row has negative excess. So the total excess is at least −1, which gives g − f(v) ≥ −1. ∎

*The extreme case.* Let g ≥ 1 and f(v) = g + 1. Then there is a Z row, rows outside I have no gaps, and the excess between consecutive Z rows is exactly 1. If two or more rows lay between two consecutive Z rows, the first and the last would both have excess ≥ 1; so exactly one row lies between them, with p = q = 1. No row of I lies beyond the first or last Z row, since the nearest one would have excess ≥ 1. Rows outside I are single bars, and a segment never has two consecutive single-bar rows, so there are none. Hence:

> f(v) = g + 1 happens only for the **alternating shapes** 1, t₁, 1, t₂, …, t_κ, 1 with every tᵢ ∈ {2, 3}, where κ is the number of gapped rows. The ray is then unique: every single bar and the middle bar of every 3-bar row are stretched, everything to their left stands still, and everything to their right moves.

*Proof of (a).* By Proposition B, Lₖ is a sum of products of segment moments with total gap number at most k, times polynomials and powers of 1/D. A root of unity is not a root of D, and L₀ = T has only the poles of D. So the claim gives (a).

### Step 2: the exact strength of the new pole

Fix k ≥ 1 and a primitive (k + 1)-th root of unity ζ. Let D, T be as in Lemma 2.

1. *Which terms matter.* By Step 1, a product of segment moments has a pole at ζ only if one segment contains all k gaps and has an alternating shape. Then there are no middle stacks, and both end stacks are present, because the shape begins and ends with a single bar. So up to terms without a pole at ζ, Lₖ is the sum over all (t₁, …, t_κ) with Σ (tᵢ − 1) = k of the alternating polyominoes whose first and last single bars carry the end-stack weights (α − β) + Tℓ, where ℓ is the bar's length.
2. *Which contacts matter.* Take E as in Step 1. S must be connected, and the only link inside S between a single bar and the neighboring gapped row is the contact with that row's leftmost bar. So E contains all contacts of single bars with leftmost bars, and likewise with rightmost bars. Single bars are cut points, so the coefficients c_E multiply over the gapped rows. Adding up c_E over the sets E that contain these four outer contacts gives, per gapped row:
   - tᵢ = 2: 1 − 4 = **−3** (all four contacts, minus the four ways to drop one);
   - tᵢ = 3: **+1** (with the middle bar attached to both sides, each outer bar contributes Σ (−1)^|F| over the nonempty F of its two contacts, which is −1, and (−1)² = 1).
3. *What is left to sum.* Every single bar now covers the full distance between the outer bars of its neighboring rows. Let Gᵢ be the number of columns strictly between the leftmost and rightmost bar of the i-th gapped row. Write q_j = xʲ/(1 − xʲ)².
   - The outer bars give (x/(1 − x))² = x q₁.
   - A 3-bar row also has a middle bar: Σ_{b=1}^{G−2} (G − b − 1) xᵇ = x^G/(1 − x)² + (G − 1)x/(1 − x) − x/(1 − x)².
   - An end bar gives Σ_c x^c ((α − β) + Tc)(c − G − 1)₊ = x^(G+2)/(1 − x)² · (T·G + const).
   - An inner single bar between G and G′, with M the larger and δ the difference, gives Σ_c x^c (c − G − 1)₊(c − G′ − 1)₊ = x^(M+2)/(1 − x)³ · (1 + x + δ(1 − x)).
4. *Transfer from row to row.* Sum over G₁, then G₂, and so on. After each step the partial sum is a combination of terms x^(hG) p_h(G) with polynomials p_h, where the largest h is the number J of stretched bars met so far, and only 1 − xᵐ with m ≤ J have been divided by. In the step from G to G′, a term x^(hG) p(G) produces the exponents 0 + 1 (from the lower end of the sum) and h + 1. So the largest exponent comes only from the largest one before, and its leading coefficient in G is multiplied by x²/(1 − x)³ · λ_J, where

     λ_j = Σ_{i≥0} x^(−ji)(1 + x + i(1 − x)) + Σ_{i≥1} x^((j+1)i)(1 + x + i(1 − x)) = (1 − x)³ x^(2j) / ((1 − xʲ)²(1 − x^(j+1))²),

   the first sum being read as a rational function. So each inner single bar contributes exactly **x q_J q_(J+1)**. In a 3-bar row only the term x^G/(1 − x)² raises the largest exponent.
5. *Result.* Put e = x²/(1 − x)² = x q₁ and

     C₁ = −3x q₁ · e,  C₂ = q₁² · e − 3x q₁ · x q₁q₂ · C₁,
     C_j = −3x q₁ · x q_(j−1) q_j · C_(j−1) + q₁² · x q_(j−2) q_(j−1) · C_(j−2)  (j ≥ 3).

   (Here x q₁ · 1/(1 − x)² = q₁².) The last sum is Σ_G T² · e · C_k · G² x^((k+1)G) plus terms of lower degree in G or with smaller exponent, and Σ_G G² z^G has leading term 2/(1 − z)³. Hence

     **lim_{x→ζ} (1 − x^(k+1))³ Lₖ(x) = 2 T(ζ)² · e(ζ) · C_k(ζ).**

   So the pole has order at most 3, and exactly 3 if C_k(ζ) ≠ 0. (T(ζ) ≠ 0 and e(ζ) ≠ 0, since ζ ≠ 0, 1 and D(ζ) ≠ 0.)

### Step 3: the coefficient is never 0

Lₖ has rational coefficients, so its coefficients at the primitive (k + 1)-th roots of unity are conjugate, and it is enough to take ζ = e^(2πi/(k+1)).

1. Then q_j(ζ) = −σ_j with σ_j = 1/(4 sin²(πj/(k + 1))) > 0 for 1 ≤ j ≤ k. Put w = ζ⁻³ and C_j(ζ) = ζ^(2j−1) e R_j. The recursion becomes R₀ = 1, R₁ = 3σ₁, R₂ = 9σ₁³σ₂ + σ₁² w, and in general

     R_j = a_j R_(j−1) + b_j w R_(j−2), with a_j, b_j > 0.

2. *If w ≠ −1:* write w = e^(iθ) with |θ| < π, and take θ ≥ 0 (otherwise conjugate). The ratios r_j = R_j/R_(j−1) satisfy r₁ > 0 and r_j = a_j + b_j w/r_(j−1). If r_(j−1) is nonzero with argument in [0, θ], then so has w/r_(j−1), and adding a_j > 0 stays inside this angle, which is smaller than π. So r_j ≠ 0 for all j, and R_k ≠ 0.
3. *If w = −1:* then ζ³ = −1, so k + 1 = 2 or 6. For k + 1 = 2, R₁ = 3σ₁ ≠ 0. For k + 1 = 6, σ₁, …, σ₅ = 1, 1/3, 1/4, 1/3, 1, and R₀, …, R₅ = 1, 3, 2, −1/2, −7/24, −1/4. So R₅ ≠ 0. (The limit in Step 2 is then exactly 1/8.)

This proves (b). ∎

### Step 4: not D-finite

Suppose Σ_j Q_j(x, y) ∂ʲG/∂yʲ = 0 with polynomials Q_j, not all 0. Comparing coefficients of powers of y gives a recurrence

  A₀(x, k) Lₖ(x) + A₁(x, k) L_(k−1)(x) + … + A_r(x, k) L_(k−r)(x) = 0 for all large k,

where the A_i are polynomials and A₀ ≠ 0. Let d be the degree of A₀ in x. For all but finitely many k, A₀(x, k) is not the zero polynomial in x, so it has at most d roots.

Let ζ be a primitive (k + 1)-th root of unity. By (a), none of L_(k−1), …, L_(k−r) has a pole at ζ. By (b), Lₖ does. So A₀(ζ, k) = 0. This holds for all φ(k + 1) primitive roots, so φ(k + 1) ≤ d for all large k. But φ(k + 1) → ∞, a contradiction.

A series that is rational, algebraic, or D-finite in both variables is D-finite in y, so G is none of these. ∎

### The Lean proof

Lean checks (a), (b) and (c) as `Lk_orders`, `Lk_pole` and `not_dfinite`. Steps 3 and 4 follow the text above. Steps 1 and 2 are arranged differently, without polyhedra or the transfer from row to row:

1. *Shifts.* Instead of rays, use the operation "move everything to the right of a cut one column over". It adds a fixed number f of cells. Summing over all shapes and comparing with the shifted shapes multiplies the series by 1 − x^f, up to shapes that cannot be shifted back. Repeating this leaves finitely many shapes, so the series is a polynomial over a product of factors 1 − x^f.
2. *Counting.* The bound f ≤ g + 1, and the alternating shapes as the only case of equality, are the same count of rows as in Step 1.
3. *Strength.* For an alternating shape, each bar end other than the starting one has its own cut. Applying all these shifts leaves one shape, so the value at ζ is an explicit product. Summing over the shapes gives

  lim_{x→ζ} (1 − x^(k+1))³ Lₖ(x) = 2 T(ζ)² · ζ⁻¹ σ₁² · R_k,

  with σ_j and R_k as in Step 3. This is the limit in Step 2 written out (`Lk_strength`).

In (c), Lean takes the coefficients in ℂ[x, y], and the statement is about the numbers of polyominoes themselves.

### The same argument in the language of Polyomino Combinatorics

This is a description, not part of the proof. The words in bold are from the author's notes.

- **Slide with a cut.** Cut a shape from top to bottom and slide the right part one column over. Bars that cross the cut get one cell longer:

  ```
  ####        #####
  #..#   →    #...#
  ####        #####
  ```

- **Local equality.** The two shapes are declared interchangeable, A ~ B, and the difference in blocks is recorded. Here it is 2. For shapes with k gaps the record is at most k + 1, and k + 1 is reached only by the alternating shapes.
- **Microsystem.** The shapes with a fixed list of bars per row, together with these slides, form a microsystem. A cut that adds f blocks contributes the factor 1/(1 − xᶠ).
- **Flattening.** The shapes are turned into numbers only at the end. The largest record k + 1 survives flattening, as a pole at the (k + 1)-th roots of unity that no smaller number of gaps has.
- **Conclusion.** Every extra gap allows a slide with a larger record than any before. A D-finite formula has room for only finitely many of them, so no such formula covers all k.

### Checks by computer

`work/pole_check.py` tests the parts of this proof separately. None of these checks is used in it.

- `shapes`: for all 52 segment shapes with up to 3 gaps, the exact moments have only poles of order at most g + 1, and order g + 1 occurs exactly for the 6 connected alternating shapes with gaps, always with exponent 3.
- `exact`: the limit in Step 2 agrees with the exact L₁, L₂, L₃ to 15 digits.
- `numeric`: for k = 4, where no exact formula has been computed, the automaton evaluated near a primitive 5th root of unity gives 0.011203 − 0.022226i, against the predicted 0.011203 − 0.022230i. There is no sign of a pole at orders 6 to 9.

## Exact formulas for k = 2 and k = 3. Computed exactly.

`exact_gf.py` adds up the finite sums of Propositions A and B over the integers, with no series fitting. The results are exact provided the program is correct. They also agree with brute force for every n ≤ 20, and L₃ agrees with the 100 saved grammar counts modulo 2⁶¹ − 1. Both fractions are in lowest terms.

- **L₂** = x⁷ P₂(x) / (D³ (1 − x²)⁶ (1 − x³)³). Coefficients: 3, 49, 452, 3094, 17597, 88390, 407118, …

  P₂ = 3 + 4x − 13x² − 56x³ − 45x⁴ + 51x⁵ + 145x⁶ + 123x⁷ − 222x⁸ − 184x⁹ + 55x¹⁰ + 128x¹¹ + 5x¹² − 396x¹³ + 235x¹⁴ − 175x¹⁵ + 287x¹⁶ + 103x¹⁷ − 147x¹⁸ − 156x¹⁹ − 183x²⁰ + 317x²¹ − 147x²² + 68x²³ − 100x²⁴ + 11x²⁵ + x²⁶

- **L₃** = x⁹ P₃(x) / (D⁴ (1 − x)¹⁵ (1 + x)⁹ (1 + x + x²)⁵ (1 + x²)³). Coefficients: 4, 120, 1590, 14204, 99730, 594867, 3158580, …

  P₃ = 4 + 36x − 162x² − 118x³ + 62x⁴ + 663x⁵ + 2793x⁶ − 159x⁷ − 1624x⁸ − 8449x⁹ + 601x¹⁰ + 7518x¹¹ + 181x¹² + 24543x¹³ − 43612x¹⁴ + 54199x¹⁵ − 65137x¹⁶ + 58061x¹⁷ − 31990x¹⁸ − 38106x¹⁹ + 88436x²⁰ − 166269x²¹ + 261513x²² − 278723x²³ + 253904x²⁴ − 176353x²⁵ + 23229x²⁶ + 125566x²⁷ − 251347x²⁸ + 323634x²⁹ − 347235x³⁰ + 291093x³¹ − 186848x³² + 87165x³³ − 1879x³⁴ − 67498x³⁵ + 105649x³⁶ − 123544x³⁷ + 117921x³⁸ − 96795x³⁹ + 56318x⁴⁰ − 24532x⁴¹ + 11178x⁴² − 722x⁴³ + 792x⁴⁴ − 175x⁴⁵ + 17x⁴⁶ + x⁴⁷

These formulas were first found by fitting the grammar counts. The exact computation confirms them.

## Sizes and gaps. Proved, and checked in Lean (`Smallest.lean`).

A polyomino with n cells and k gaps exists exactly when n ≥ k + 1 + ⌈2√(2k)⌉. The proof is Proposition 2.5 of the paper.

## Open

- The exact exponents of the root-of-unity factors for general k. Theorem 3 settles the last one in each row: order k + 1 has exponent 3, and higher orders do not occur. Data for k = 1, 2, 3 in irreducible factors:

  | k | D | 1 − x | 1 + x | 1 + x + x² | 1 + x² |
  |---|---|---|---|---|---|
  | 1 | 2 | 3 | 3 | – | – |
  | 2 | 3 | 9 | 6 | 3 | – |
  | 3 | 4 | 15 | 9 | 5 | 3 |

- The constants cₖ and how they combine. Adding up all the layers gives the full polyomino count, whose growth rate is 4.0626 rather than λ₀. So the layers' contributions cannot be summed term by term, and that is where the difficulty of the full problem lives.
- Whether G(x, 1), the count of all polyominoes, is D-finite. Theorem 3 does not decide this.
- Novelty: check the sequences above on the OEIS and in the literature on k-convex polyominoes.

## Files

All scripts are in `work/`: `proof1gap.py`, `stackden.py`, `grammark.py`, `scccheck.py`, `scccheck_full.py`, `exact_gf.py` (needs python-flint), `pole_check.py` (needs python-flint and mpmath) with `segval.cpp`, `test3.py`, `minimal3b.py`, `gk3_100.json`.
