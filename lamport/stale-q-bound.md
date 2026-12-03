# Lamport-style Proof: Stale-$q$ Overrun Work Bound (Assumption 1)

**Claim.** If a request arrives at $t_1$ seeing best-effort work $W_1 \le f + k_{\max}$ and holds the GPU until $t_{\text{end}}$ so that the tracker $q$ passes ($W_{\text{tracked}}(t_{\text{end}}) = 0$) while $W_{\text{rem}} \le W_1$ still waits unexecuted, then after a second feed-control-admitted trace up to $t_2$, the next request meets total best-effort work $W_{\text{rem}} + W_{\text{new}} \le 2(f + k_{\max})$.

1. **First cycle bound.** Applying the Work-in-Flight Bound (`claim:work-in-flight`) to the trace before $t_1$ gives $W_1 \le f + k_{\max}$, hence $W_{\text{rem}} \le f + k_{\max}$.
2. **Second cycle bound from lapsed tracker.** At $t_{\text{end}}$, the lapsed tracker reports $0 \le f + k_{\max}$ queued work. Applying `claim:work-in-flight` to the subsequent feed-control trace up to $t_2$ gives newly admitted work $W_{\text{new}} \le f + k_{\max}$.
3. **Sum.** Adding Steps 1 and 2 yields $W_{\text{rem}} + W_{\text{new}} \le 2(f + k_{\max})$. $\blacksquare$
