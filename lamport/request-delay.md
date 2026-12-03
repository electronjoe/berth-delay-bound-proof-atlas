# Lamport-style Proof: Arrival-Deadline Request Delay Bound

**Claim.** When a request arrives at $t_{\text{req}}$ after a valid feed-control trace and sees $n$ best-effort GPU context turns of slice at most $s$ and switch cost at most $c_s$ (with the request gate blocking new launches), total request delay satisfies $\Delta \le \min(f + k_{\max}, n s) + n c_s$, and saturates at $n s + n c_s$ once $n s \le f + k_{\max}$.

1. **Work-in-flight bound.** By the upstream Work-in-Flight Bound (`claim:work-in-flight`), total best-effort work on the GPU at $t_{\text{req}}$ satisfies $W \le f + k_{\max}$.
2. **Split delay into work and switch cost.** Writing turn $j$ as $(w_j, c_j)$, total delay is $\Delta = \sum_{j=1}^n w_j + \sum_{j=1}^n c_j$.
3. **Bound best-effort execution work two ways.**
   - **3.1 Conservation (request gate).** Because no new best-effort work is admitted during the request, $\sum_{j=1}^n w_j \le W \le f + k_{\max}$.
   - **3.2 Per-turn slice cap.** Because each turn executes at most $w_j \le s$, $\sum_{j=1}^n w_j \le n s$.
   - Combining 3.1 and 3.2 gives $\sum_{j=1}^n w_j \le \min(f + k_{\max}, n s)$.
4. **Bound switch overhead.** Because each turn incurs $c_j \le c_s$, $\sum_{j=1}^n c_j \le n c_s$.
5. **Combine and check saturation.** Adding Steps 3 and 4 gives $\Delta \le \min(f + k_{\max}, n s) + n c_s$. When $n s \le f + k_{\max}$, $\min(f + k_{\max}, n s) = n s$, so $\Delta \le n s + n c_s$ independent of $k_{\max}$. $\blacksquare$
