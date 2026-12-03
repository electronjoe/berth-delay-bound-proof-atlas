# Lamport-style Proof: Work-in-Flight Bound ($W \le f + k_{\max}$)

**Claim.** Starting from an initial GPU state with at most $f + k_{\max}$ queued best-effort work, after any time-ordered sequence of feed-control-admitted launches across $p$ processes sharing queue budget $f$ (each kernel having duration $d \in [0, k_{\max}]$) up to request arrival time $t_{\text{req}}$, the total best-effort work on the GPU at $t_{\text{req}}$ satisfies $W \le f + k_{\max}$.

1. **Base case (no launches admitted before $t_{\text{req}}$).**
   - Since $t_{\text{prev}} \le t_{\text{req}}$, for every process $j \in \{1, \dots, p\}$, $\max(0, q_j - t_{\text{req}}) \le \max(0, q_j - t_{\text{prev}})$.
   - Summing over all $p$ processes gives $W(t_{\text{req}}) \le W(t_{\text{prev}}) \le f + k_{\max}$.
2. **Inductive step (launch $(i, t, d)$ admitted at time $t \in [t_{\text{prev}}, t_{\text{req}}]$).**
   - **2.1 Queue bound before admission.** By feed control (§3.2), the launch is admitted only if total outstanding work at time $t$ satisfies $W_{\text{pre}}(t) = \sum_j \max(0, q_j - t) \le f$.
   - **2.2 Exact backlog update.** Process $i$ updates $q_i' = \max(t, q_i) + d$ while $q_j' = q_j$ for $j \ne i$. Because $d \ge 0$, $\max(0, (\max(t, q_i) + d) - t) = \max(0, q_i - t) + d$, so $W_{\text{post}}(t) = W_{\text{pre}}(t) + d$.
   - **2.3 Kernel bound.** Since $W_{\text{pre}}(t) \le f$ and $d \le k_{\max}$, $W_{\text{post}}(t) \le f + k_{\max}$.
   - **2.4 Induction.** Applying the inductive hypothesis to the remaining launches from $(t, q')$ up to $t_{\text{req}}$ yields $W(t_{\text{req}}) \le f + k_{\max}$. $\blacksquare$
