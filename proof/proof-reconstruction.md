# Reconstruction of the excess-four proof

Theorem 1.1 asserts complete EFX for $n$ agents and $n+4$ indivisible goods. This reconstruction follows the named intermediate results and uses the shorter ending in Appendix G. The [manuscript](EFX_EXCESS_FOUR_MANUSCRIPT.pdf) gives the full exchanges. To check an individual branch, use the equation numbers in the [Appendix B](case-audit/appendix-B.md), [Appendix D](case-audit/appendix-D.md) and [Appendix E](case-audit/appendix-E.md) case notes.

## 1. Preserve the physical deletion convention

For each observer $i$, bundle $X_j$ and actual $g\in X_j$, the condition is

$$
v_i(X_i)\ \geq\ v_i(X_j\setminus\{g\}).
$$

Let $\Delta$ be the least positive absolute difference between any two subset values in the same row, or $1$ if all such differences vanish. Give good $g_k$, indexed from zero, a bonus $\Delta 2^k/2^{m+2}$ in every row. The total bonus is less than $\Delta/4$. Every strict comparison survives and every tie between different subsets is broken by their distinct binary sums. A violation under the original values would still be a strict violation under the perturbed values, for the very same deleted good. It therefore suffices to prove the theorem for positive generic values (Lemma 3.1).

Assume that no complete EFX allocation exists. Fix an order $\prec$ on the agents, and maximise the utility vector in that order over **all partial EFX allocations**. This finite set contains the empty allocation. Denote a maximiser by $X$ and write $u_i=v_i(X_i)$. A complete EFX construction ends the argument immediately. A partial construction ends it when it raises the first changed coordinate. This distinction allows a complete construction to lower some agents' utilities.

## 2. Extract three unenvied pairs

Draw an old envy edge $i\to j$ when $v_i(X_j)>u_i$. A directed envy cycle would improve all participants by rotation. If some subset of a proposed bundle improves an agent, choose a preferred subset of minimum size over **all** agents. Every one-good deletion of that subset is safe at every old floor, since a smaller preferred set would violate minimality. A cycle using such subsets also yields an improvement when its free-good labels are distinct and each old bundle is used once (Lemmas 4.3–4.4).

Every free good is worth at most $u_i$ to observer $i$. Every bundle is nonempty, and every singleton has an envier, since an unenvied singleton can safely absorb a free good. Lemmas 5.1–5.2 exclude at most two nonsingletons, including the case where one of the two original bundles has more than two goods. The detailed two-bundle exchange is in A.1. With at least three nonsingletons and a nonempty pool $\mathcal F(X)$, the count

$$
4=\lvert\mathcal F(X)\rvert+\sum_i(\lvert X_i\rvert-1)
$$

forces exactly three pairs and one free good $p$. The old envy graph is acyclic, and all its sources are pair holders. The two-source exchanges in A.2 rule out exactly two sources, and Lemma 5.4 rules out a unique source. Hence all three pairs are unenvied (Corollary 6.5). For the seven goods $K$ in the pairs and the pool, every agent satisfies $u_i\geq\kappa_i=\max_{g\in K}v_i(g)$. Two core goods placed together therefore have safe individual deletion tails at every old floor.

## 3. Find the two old singletons that control the matching

An active agent prefers $p$ together with some good in a source pair to its old bundle. A source reaches an agent along old envy edges, with length zero allowed. The following implications fix the labels used in the rest of the proof.

| Manuscript route | Deduction and the scope of the case split |
|---|---|
| §§7–8, B–C | A marked edge records a path to an active agent whose favourite allocated core good belongs to the target source and whose path contains a distinct earlier agent. The multiple-mark and sole-mark cases are excluded. A separate exchange excludes a dead source preceding the earliest active agent $q$. Thus $q$ precedes each distinct source. |
| §§9–10, D.1–D.3 | Normalise the pairs as $A=\{x,\alpha\}, B=\{y,\beta\}, C=\{F,G\}$ at $a,b,c$. The anchor wants $Q=\{p,y\}$ and $b$ favours $y$ among all seven goods. A two-good deletion of $A\cup\{\beta\}$ preferred by the initial guard has the form $J=\{x,\beta\}$ after relabelling. |
| §§10–11, D.4–D.6 | A matching starts at the unmatched source $b$. An alternating augmentation to a free residual good, or a qualifying residual pair at a reachable row, produces a partial EFX allocation improving $q$ while protecting earlier rows. This gives a cut $U$. The source-guard, nondead-target and private-entry cases are excluded. The initial guard has both $a$ and $c$ ancestry, and its minimal nonsource ancestors hold singletons envied by exactly $a,c$ (Proposition 11.10). |
| §12, E.1 | Retain one such shared singleton $h$ and an actual private singleton $r$ envied only by $a$. There are disjoint old paths from their owners to the initial guard and to the uniquely $a$-reached active agent $s$, respectively. Set $D_0=\{p,F\}$ at $s$, with $v_s(F)\geq v_s(G)$. |
| §13, E.2–E.4 | A complete candidate with the residual triple $\{\alpha,y,G\}$ must have an ordinary deletion guard. Its current utility is at least its old one. The ancestry and deletion cases leave an old $h$-supported preferrer of $\{y,\alpha\}$. The shared $\{y,G\}$ case uses the matching of three released old goods (Lemmas 13.11–13.13). |
| §14, E.5–E.6 | The opposite endpoint wants $\{p,x\}$, $q$ has shared ancestry, $b$ is dead, $q\prec b\prec a,c$, and $q\prec s$. The favourite of $c$ is $G$ or $\beta$. Swapping the roles of $a,c$ with the actual supports in E.6 excludes every old $h$-supported preference for $\{\beta,G\}$ (Lemma 14.6). |

An $h$-supported row is reachable from the old owner of $h$. The set $R$ of descendants of the old owner of $r$ lies in $U$, and $q$ lies outside $U$. Inside $U$, an earlier row must retain $u_i$. A later row can use the cut threshold $\kappa_i=\max\{v_i(p),v_i(y)\}$ in Lemma 12.4. These bounds are different and are used at different stages.

## 4. Capture a deletion guard while keeping the pair holder

Fix $s:D_0$. Let $S$ be the nonsources other than $s$, $\Omega$ the set of all old singleton goods and $L=K\setminus D_0$. Choose a two-good $P\subset L$ and a bijection $\nu$ from $S$ to the singleton blocks of $\Omega\setminus\{h,r\}$ together with $P$. Require $v_j(\nu(j))\geq u_j$. The two old paths give one such matching with $P=J$. Use any Pareto-undominated matching over **all** these choices. Write $t_0$ for the holder of $P$ and $V_j=v_j(\nu(j))$.

First, $P$ is a best two-good subset of $L$ for $t_0$. If $t_0$ strictly preferred another pair, changing that one block would preserve every floor and improve $t_0$.

Next, Lemma 15.3 and F.1 assign the residual triple $T=L\setminus P$ and the two old entries to the sources. They check the three sources and $s$. Some $\iota\in S$ must therefore strictly prefer a two-good deletion $D\subset T$ to $V_\iota$.

Draw the strict envy graph of the **selected blocks** on $S$. A cycle would improve the matching by rotation. A path from $t_0$ to $\iota$ would let each internal row take its successor's block and let $\iota$ take $D$. This uses exactly the old singleton blocks and replaces $P$ by $D$. It is a feasible strict Pareto improvement, including when the path has length zero. Thus no such path exists.

Choose a source of this acyclic graph reaching $\iota$. Its block is an old singleton $\{z\}$, since its path avoids $t_0$. Every selected row already covers $z$, as the source has no incoming edge. Shifting this path and giving $\iota$ the pair $D$ exposes $z$, leaves $P$ at $t_0$, and weakly improves every selected utility. Whenever a full matching of the old blocks covering both $u_j$ and $v_j(z)$ is needed, the original $\nu$ supplies it immediately.

The fixed holder $s$ still requires a separate comparison. F.2 completes the allocation if any high source test for $z$ succeeds. If $s:D_0$ also covers $z$, F.2 either places the pair consisting of $z$ and the remaining core good at a source, or restores $\nu$ and appends a core good to $z$. In the exceptional triple $T=A\cup\{\beta\}$, the appended good is $\beta$ and source $a$ receives its intact pair $A$. Appendix G gives both restorations explicitly. Absence of a completion forces $v_s(z)>v_s(D_0)>u_s$.

## 5. Return to the original priority

Each reassigned old singleton determines an edge to its **old** owner. That edge is strict by genericity and the old floor. Injectivity and old acyclicity leave three disjoint paths from the old owners of $h,r,z$ to $s$ and the two pair holders. The $h$ path cannot end at uniquely $a$-reached $s$. The $z$ path cannot end there either, since $s$ now has an old envy edge to the old owner of $z$. Thus the $r$ path ends at $s$. Concatenating that path, this edge, and the $z$ path places the last endpoint in $R$.

F.3 lists four disjoint pair combinations and gives explicit exits for the two with an $h$-supported $\{\beta,\alpha\}$. Lemma 14.6 excludes the $h$-supported $\{\beta,G\}$ case. The remaining pairs are $\{y,\alpha\}$ on the $h$ path and $\{x,G\}$ on the $z$ path. In the selected matching its pair holder was $c$-reached, which excludes $\{x,G\}$ by the old cut. Hence $P=\{y,\alpha\}$ stays at $t=t_0$, and the guard $i=\iota$ holds $\{x,G\}$. Comparing $P$ at $t$ with $\{y,x\}$ and $\{y,G\}$ gives

$$
v_t(\alpha)\geq\max\{v_t(x),v_t(G)\}.
$$

Lemmas 16.7–16.8 and 17.2 give $i\prec q\prec b\prec t$, $i\prec s,c$, and $v_c(r)>\kappa_c=v_c(G)$. Retain the internal old path shifts and every off-path old singleton, then assign

| Agent | $t$ | $s$ | $i$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|---|---|
| Bundle | $\{\alpha\}$ | $\{p\}$ | $\{x,G\}$ | $\{h\}$ | $\{y\}$ | $\{r\}$ |

The pool is $\{z,F,\beta\}$. The only nonempty deletion tails are $x$ and $G$. Agent $t$ covers both by the displayed comparison. Agent $s$ has its core favourite $p$, $a$ improves through $h$, $b$ has its core favourite $y$, and $c$ has $r$ worth more than its core favourite. All remaining rows retain or improve their old utility. The allocation is partial EFX, $i$ strictly improves, and every possible loser in $\{t,s,b,c\}$ follows $i$. This contradicts the choice of $X$. Lemma 3.1 now transfers completeness and every physical deletion test to the original nonnegative values.
