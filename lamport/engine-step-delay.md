# Lamport-style Proof: Engine-Step Slack-Rule Delay & SLO Bound

**Claim.** Under feed control and the slack rule $t + f + c < \mathit{need\_by} = b + D - r - g$, once slack closes at $t_{\text{close}} \le \mathit{need\_by}$, over $n$ post-close best-effort turns at default slice $s_d$ and switch cost $c_s$: (1) post-close delay is $\Delta \le \min(f + k_{\max}, n s_d) + n c_s$; (2) if $\min(f + k_{\max}, n s_d) + n c_s \le g$ and actual remaining work $r_{\text{actual}} \le r$, then completion time satisfies $t_{\text{close}} + r_{\text{actual}} + \Delta \le b + D$.

1. **Work remaining at slack close.** By the Work-in-Flight Bound (`claim:work-in-flight`) evaluated at $t_{\text{close}}$, remaining best-effort work on the GPU satisfies $W \le f + k_{\max}$.
2. **Post-close delay bound.** Because no new best-effort launches are admitted after $t_{\text{close}}$, across $n$ turns of slice at most $s_d$ and switch cost at most $c_s$:
   - Total best-effort work executed satisfies $\sum w_j \le W \le f + k_{\max}$ and $\sum w_j \le n s_d$, hence $\sum w_j \le \min(f + k_{\max}, n s_d)$.
   - Total switch cost satisfies $\sum c_j \le n c_s$, giving $\Delta \le \min(f + k_{\max}, n s_d) + n c_s$.
3. **SLO target satisfaction.** Expanding $\mathit{need\_by} = b + D - r - g$, from $t_{\text{close}} \le b + D - r - g$, $r_{\text{actual}} \le r$, and $\Delta \le \min(f + k_{\max}, n s_d) + n c_s \le g$, summing yields $t_{\text{close}} + r_{\text{actual}} + \Delta \le b + D$. $\blacksquare$
