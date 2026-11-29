"""Diagnostic orbit engine for Althoefer Prizes 1 & 2 (BOUNDED DIAGNOSTIC ONLY).
T_X(n) = odd part of (X*n+1) for odd n. Implementation #1 (primary)."""
import sys, json, time

def T(X, n):
    m = X * n + 1
    return m >> ((m & -m).bit_length() - 1) if False else m // (m & -m)  # divide by lowbit = 2^v2

def orbit(X, n0, max_steps, max_digits):
    """Returns dict: outcome in {'one','cycle','cap_steps','cap_size'},
    steps, max_val_digits, cycle (list) if found."""
    seen = {n0: 0}
    seq = [n0]
    n = n0
    maxd = len(str(n0))
    for t in range(1, max_steps + 1):
        n = T(X, n)
        d = n.bit_length()
        if d > maxd: maxd = d
        if n == 1:
            return {"outcome": "one", "steps": t, "max_bits": maxd, "cycle": None}
        if n in seen:
            cyc = seq[seen[n]:]
            return {"outcome": "cycle", "steps": t, "max_bits": maxd, "cycle": cyc}
        if d > max_digits * 3322 // 1000:  # approx digits->bits
            return {"outcome": "cap_size", "steps": t, "max_bits": maxd, "cycle": None}
        seen[n] = t
        seq.append(n)
    return {"outcome": "cap_steps", "steps": max_steps, "max_bits": maxd, "cycle": None}

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prize2":
        max_steps = int(sys.argv[2]) if len(sys.argv) > 2 else 50000
        t0 = time.time()
        # checkpointed single run with manual loop for logging
        n = 1; seen = {1: 0}; seq = [1]; maxv = 1; maxt = 0
        result = None
        for t in range(1, max_steps + 1):
            n = T(9, n)
            if n > maxv: maxv, maxt = n, t
            if n == 1:
                result = ("one", t, None); break
            if n in seen:
                result = ("cycle", t, seq[seen[n]:]); break
            seen[n] = t; seq.append(n)
            if t % 5000 == 0:
                print(f"checkpoint step={t} bits={n.bit_length()} max_bits={maxv.bit_length()} elapsed={time.time()-t0:.1f}s", flush=True)
        if result is None:
            result = ("cap_steps", max_steps, None)
        out = {"X": 9, "n0": 1, "outcome": result[0], "steps": result[1],
               "max_bits": maxv.bit_length(), "max_at_step": maxt,
               "cycle": result[2], "elapsed_s": round(time.time() - t0, 1)}
        print(json.dumps(out))
        with open("prize2_result.json", "w") as f: json.dump(out, f, indent=1)
    elif mode == "survey":
        xmax = int(sys.argv[2]); nmax = int(sys.argv[3])
        summary = {}
        all_cycles = {}
        for X in range(5, xmax + 1, 2):
            counts = {"one": 0, "cycle": 0, "cap_steps": 0, "cap_size": 0}
            memo = {}
            for n0 in range(1, nmax + 1, 2):
                if n0 in memo:
                    counts[memo[n0]] += 1; continue
                r = orbit(X, n0, 3000, 300)
                counts[r["outcome"]] += 1
                memo[n0] = r["outcome"]
                if r["outcome"] == "cycle":
                    cyc = r["cycle"]
                    k = cyc.index(min(cyc))
                    canon = tuple(cyc[k:] + cyc[:k])
                    all_cycles.setdefault(X, {})
                    if canon not in all_cycles[X]:
                        all_cycles[X][canon] = n0
            summary[X] = counts
            print(f"X={X}: {counts}", flush=True)
        with open("survey_summary.json", "w") as f: json.dump(summary, f, indent=1)
        with open("survey_cycles.json", "w") as f:
            json.dump({str(X): [list(c) for c in cs] for X, cs in all_cycles.items()}, f, indent=1)
        print("distinct cycles per X:", {X: len(cs) for X, cs in all_cycles.items()})
