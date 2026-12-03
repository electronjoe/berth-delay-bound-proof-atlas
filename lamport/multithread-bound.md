# Lamport-style Proof: Multi-Thread Per-Process Work Bound (Assumption 2)

**Claim.** If one best-effort process runs $m$ launching threads, each independently enforcing the single-thread FIFO queue bound with budget $f$ and max kernel duration $k_{\max}$ up to request arrival $t_{\text{req}}$, total best-effort work in flight across all $m$ threads satisfies $\sum_{i=1}^m W_i \le m(f + k_{\max})$.

1. **Per-thread bound.** For each thread $i \in \{1, \dots, m\}$, applying the Work-in-Flight Bound (`claim:work-in-flight`) with $p = 1$ to thread $i$'s trace gives $W_i \le f + k_{\max}$.
2. **Aggregate across threads.** Summing the $m$ inequalities over $i \in \mathrm{Fin}\,m$ gives $\sum_{i=1}^m W_i \le \sum_{i=1}^m (f + k_{\max}) = m(f + k_{\max})$. $\blacksquare$
