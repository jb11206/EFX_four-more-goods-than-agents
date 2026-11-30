# Mathematical audit

**Verdict on Theorem 1.1.** The corrected manuscript proves that every instance with $n\geq 1$ agents, exactly $n+4$ indivisible goods and finite nonnegative additive valuations has a complete EFX allocation. The deletion may be any physical good, including one worth zero to the observer. The mathematical audit found no remaining gap in the deductions leading to the theorem.

## Case audit of Appendices B, D and E

The three case notes cover all 18 subsections, including the unnumbered menus and path exchanges. They follow each allocation from the standing hypotheses, identify which rows can lose utility, and check the deletion bounds at those rows. In a partial allocation the proof also needs a strict gain before every possible loss in the original priority order. The equation numbers below match both the PDF and the TeX.

| Appendix | Equations | What the cases establish |
|---|---:|---|
| [B · Marked edges](case-audit/appendix-B.md) | B.1–B.52 | The opposing-path menu excludes two marked edges and both possible types of target for a sole marked edge. Rejection tests use each lowered observer's actual bundle. |
| [D · Anchor and initial guard](case-audit/appendix-D.md) | D.1–D.90 | The source guards, nondead-target cases and private initial entries all have exits. The alternating cut preserves the real old utility of each earlier row. |
| [E · Shared and private entries](case-audit/appendix-E.md) | E.1–E.77 | The three deletion choices, both opposite active targets, the two anchor ancestries and the source swap yield the support and exclusion statements needed for the final matching. |

**Repair in D.4.1.** In the last exit before (D.65), an earlier edition said that every row of the original cut was self-matched. Source $b$ is unmatched. Write the alternating path as $b=i_0,\ldots,i_k$. For $j<k$, give $i_j$ the old singleton matched to $i_{j+1}$. Give the separate pair $P_\star$ to $i_k$. When $k=0$, $b$ receives the pair directly. The shifted singletons are distinct and belong to cut rows. Every other cut row retains its old singleton, and every outside singleton can return to its old owner. The edges and the pair at the sink meet their respective thresholds. With $a:T,c:Q$, the three core blocks partition the seven goods. This proves the disputed completion for every path length.

There is also a two-case proof of (D.65) specific to this source guard. Equation (D.61) gives $v_c(x)>v_c(y)$. The triple $T=\{x,\alpha,E\}$ therefore exceeds $v_c(y)$, and $v_c(p)\leq v_c(E)$. If $v_c(T)\geq\kappa_c$, give $T$ to $c$, keep the anchor path ending in $Q$, and give $P_\star$ to the sink. If $v_c(T)<\kappa_c$, only $\beta$ or $D$ can be the maximising good. Both belong to $P_\star$, so $c:P_\star$ covers the whole triple. Give $a:T,b:Q$ and restore the old nonsources. The disputed third branch would require $v_c(y)>v_c(T)$. The general restoration remains available in D.2.1, where (D.61) is unavailable.

**Path choices and old goods.** D.3.2 now obtains the full path through each chosen private entry $h$ by prefixing its suffix with the actual old edge from $c$ to the owner of $h$. In E.5.1 the old good $r$ is released to $c$, while each internal path row takes its successor's old singleton. In the second allocation of E.6 the $h$ suffix shifts, and the distinct off-suffix owner of $\sigma$ keeps $\sigma$ and gains $F$. These assignments account for every physical good, including when a suffix has length zero.

**How the cases finish the proof.** A lexicographically greatest partial EFX allocation in a putative counterexample must have three unenvied pairs and one free good (§§3–6). B and C place the earliest active agent before the other relevant sources. D and §12 produce the shared and private entries used in E. E and §14 restrict the remaining pair preferences. The exchanges in §§15–17 and F, or the shorter final argument in G using the indicated earlier lemmas, then give a completion or a partial EFX allocation whose first changed utility strictly increases. Both contradict the choice of counterexample. Lemma 3.1 transfers existence back through the perturbation to the original valuations. The [proof reconstruction](proof-reconstruction.md) gives the intermediate claims and their order.

## What the final exchange needs

The original ending chooses a lexicographically maximal matching that puts rows outside $R$ first. It then restores a matching at two thresholds in Lemma 16.3 and resets a component in Lemma 17.1. The following facts suffice for the shorter route.

1. **The selected pair is best for its holder.** Choose a Pareto-undominated feasible matching over every two-good label in $L$. The old singleton blocks, the fixed pair at $s$ and all real utility floors are fixed. If the holder of the variable pair strictly prefers another label, replacing just that block produces a feasible improvement. This argument needs the entire family from §15.1.
2. **The selected pair stays with that holder.** A guard strictly prefers a two-good deletion of the complementary triple. In the selected matching's strict envy graph a path from the pair holder to the guard would replace the old pair by that deletion while improving every path vertex. Choose a source reaching the guard. The resulting path avoids the pair holder and exposes a singleton that all selected rows already cover. The original selected matching now covers both restoration thresholds.
3. **The fixed holder still needs its own test.** Sourcehood in the selected matching only covers its participating rows. If $s$ also covers the exposed $z$, the explicit F.2 assignments complete the allocation. Otherwise $s$ has an old envy edge to the original owner of $z$. This edge forces the orientation of the three old paths.
4. **Only one numerical comparison is needed at the last pair holder.** F.3, Lemma 14.6 and the original $c$-ancestry exclusion identify its pair as $\{y,\alpha\}$. It still belongs to the selected holder. Comparing it with $\{y,x\}$ and $\{y,G\}$ gives $v_t(\alpha)\geq\max\{v_t(x),v_t(G)\}$. Lemma 17.2 supplies the priority and source comparisons. The final allocation then has just one pair.

Appendix G gives the argument for arbitrary finite row sets, including a zero-length capture path. Lemmas 15.1–15.3, the F.2 source and fixed-holder tests, the F.3 pair exclusions, and Lemmas 14.6, 16.7, 16.8 and 17.2 continue to enter this argument.

## Checks of the main reductions

| Location | What was checked |
|---|---|
| §§2–4 | The perturbation changes any subset difference by less than $\Delta/4$. An original EFX failure is strict even when the deleted good has value zero. The global minimum defining a champion makes every deletion safe for every observer. A cycle exchange requires distinct physical free-good labels. |
| §5 and A.1 | The two-nonsingleton argument splits by whether the latest special vertex is a singleton or a source, then by a strict comparison of distinct bundles. Its top and bottom parts are actual subsets of the old bundles. After this escape, the excess count forces the three-pair profile. It already rules out a counterexample for $n<3$. |
| §6 and A.2 | Assigning the pool good to an unenvied source forces a deletion guard if the allocation cannot complete. A return along the same source's old path is a partial Pareto improvement. The two-source proof uses the exclusive ancestries to separate paths and checks the possible utility loss of the exceptional receiver in its final pair/triple alternatives. |
| §§7–8 and B–C | For two distinct marked edges on three sources the possibilities are reversal, consecutive edges, common tail or common head. The sole-mark cases then split on whether its target is dead. Turning these graph statements into allocations uses the menu proofs in B. Excluding a dead source before the earliest active row additionally uses C. |
| §§9–11 and D | In the base cut, threshold edges go to eligible goods and matching edges go back to their current owners. The path to $q$ lies outside the cut. An earlier row uses its real old utility, even when this exceeds its core maximum. A minimal nonsource ancestor of the initial guard can have source enviers $\{a\},\{c\}$ or $\{a,c\}$ once $b$ ancestry is excluded. D.6 supplies the private-entry exits needed for Proposition 11.10. |
| §§12–14 and E | The original triple guard is tested at its current utility, which is at least its old one. The three-hole exchange in Lemma 13.11 follows an alternating path between two actual matchings and preserves the old floors. At the shared/private entries, an intersection between the $h$-to-guard and $r$-to-$s$ paths would give $s$ forbidden $c$ ancestry. The source swap in E.6 constructs a new private entry, retains the old shared $h$ and invokes Lemma 13.13 without a ranking assumption on $x,\alpha$ at the opposite endpoint. |
| §§15–17, F–G | Checked the complementary triples, the source tests, the old/selected utility distinction, both restorations for a covered $z$, the four disjoint pair possibilities, the path orientation and the final allocation. At the final partial allocation the only nonempty deletion tails are $x,G$. The possible losers are $t,s,b,c$, all later than the improving row $i$ under the original order. |

Two scope distinctions matter when using these deductions. For a complete EFX exchange, the contradiction is existence of a completion, irrespective of its utility vector. For a partial exchange, every possible loser preceding the proposed gain must be ruled out. Also, an old singleton reassigned through a matching may have a different current holder from its old owner. Reachability and the $s$-to-$z$ edge in the final argument always use the specified graph.

## An independent check of the two-threshold lemma

Lemma 16.3 is also valid as a direct application of Hall's marriage theorem. Let $i_0$ be the missing row, $Z$ the unmatched block, $f_i$ the real floors, $\eta$ the partial matching meeting both thresholds and $\rho$ the full reference meeting the real floors. Join $i$ to $B$ when

$$
v_i(B)\geq\max\{f_i,v_i(Z)\}.
$$

For a row set $A$ excluding $i_0$, the restriction of $\eta$ supplies $\lvert A\rvert$ neighbours. For a set containing $i_0$, it supplies $\lvert A\rvert-1$ distinct neighbours different from $Z$. If some member of $A$ can take $Z$, this gives the extra neighbour. Otherwise $f_i>v_i(Z)$ for every $i\in A$, so each distinct block $\rho(i)$ is eligible and these give $\lvert A\rvert$ neighbours. Hall's condition follows for every $A$. This checks the original restoration lemma independently of the choice used in Appendix G.

## Reproducible finite checks

| Check | Coverage |
|---|---|
| [Appendix case checker](case-audit/check_cases.py) | Checks the [bundle inventories](case-audit/inventories.txt) for 194 layouts and 129 additional label choices. Exact linear elimination verifies the [observer comparisons](case-audit/row-checks.txt) over positive real values, including strict and weak boundaries. Separate loops check all 15 marked-edge incidences, all 20 ways to witness the two menu rejections, 1,040 cut restorations and 872 three-vacancy matching cases. |
| [Table checker](check_tables.py) | Reads the displayed source and pair tables from the TeX. Recomputes six complements, twelve source placements and six strict linear certificates for $v_s(D_0)>v_s(T)$. For each of six labels, three deletions and nine conditional source assignments, it checks exact physical inventory and all nonempty deletion tails in each of four observer classes. This gives 162 inventories and 648 observer checks. |
| [Pair enumeration](check_tables.py) | Crosses the two allowed $r$-supported labels with the six allowed $h$-supported labels, retaining disjoint pairs. It recovers the four lines of F.3, the two lines remaining after the $\{\beta,\alpha\}$ exits and the unique line after the source swap. The underlying preference and ancestry exclusions are mathematical inputs to this enumeration. |
| [Capture checker](check_capture.py) | Exhausts $(4!)^3=13{,}824$ independent strict ranking profiles for three rows evaluating two old singletons, $P$ and $D$. Among 20,016 Pareto-undominated assignments using $P$, it checks 15,552 assignment/guard combinations. It checks every source-to-guard path in those cases, the released good, both utility floors and retention of the pair holder. Four additional constructed profiles exercise path lengths two through five. Appendix G proves the result for arbitrary length. |
| [Statement directory](EFX_EXCESS_FOUR_MANUSCRIPT.tex) | All 95 numbered results have entries. All 628 labels are unique, all 1,164 internal reference occurrences resolve, and all 13 bibliography entries are cited. Independently, the supplied and rebuilt PDFs have the same 95 result numbers and two numbered definitions. |

The appendix checker takes the stated inequalities and inventories as transcribed inputs. For each row of inequalities it first verifies that the premises are consistent, then checks that adjoining the negation of each conclusion makes them inconsistent. Its path and matching enumerations have bounded size. The proofs for arbitrary path length, the reachability exclusions, the priority order and the derivation of the premises are in the mathematical arguments. The table checker uses the real floors and the conditional source comparisons established by those arguments. This repository provides a mathematical audit with computational cross-checks. A full proof-assistant formalization is outside its scope.

## Manuscript changes

The repository edition preserves the original numbered results and all 594 original display-math blocks through Appendix F in their original order. It incorporates the four prose changes in D and E described above. Appendix G adds the alternative ending. In Proposition 17.3 the inventory sentence counts unchanged off-path singleton assignments alongside the internal path shifts. The proof directory lists Lemma 12.4 before Lemma 12.5, which uses it. Result numbers are stable across editions, although pagination differs.
