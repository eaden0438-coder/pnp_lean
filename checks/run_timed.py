#!/usr/bin/env python3
"""Run a command, record wall time and peak process-tree VmRSS to a time file."""
import os, sys, time, subprocess

def tree_rss_kb(pid: int) -> int:
    total = 0
    stack = [pid]
    seen = set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        try:
            with open(f"/proc/{p}/status") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        total += int(line.split()[1])
                        break
        except FileNotFoundError:
            pass
        try:
            with open(f"/proc/{p}/task/{p}/children") as f:
                stack.extend(int(x) for x in f.read().split())
        except FileNotFoundError:
            pass
    return total

def main() -> int:
    if len(sys.argv) < 3 or sys.argv[1] != "-o":
        print("usage: run_timed.py -o TIMEFILE cmd...", file=sys.stderr)
        return 2
    tfile = sys.argv[2]
    cmd = sys.argv[3:]
    t0 = time.time()
    proc = subprocess.Popen(cmd)
    maxrss = 0
    while proc.poll() is None:
        try:
            maxrss = max(maxrss, tree_rss_kb(proc.pid))
        except Exception:
            pass
        time.sleep(0.5)
    elapsed = time.time() - t0
    ex = proc.returncode if proc.returncode is not None else 1
    with open(tfile, "w") as f:
        f.write(f"Command being timed: {' '.join(cmd)}\n")
        f.write(f"Elapsed (wall clock) time (h:mm:ss or m:ss): {elapsed:.1f} s\n")
        f.write(f"Maximum resident set size (kbytes): {maxrss}\n")
        f.write(f"Exit status: {ex}\n")
    return ex

if __name__ == "__main__":
    sys.exit(main())
