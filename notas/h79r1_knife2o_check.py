"""H79-R1, note section 28.6: independent checks of the two-outcome candidate (notas/h79r1_knife2o.py).

  verify: re-evaluate one y contract (s00, s01, sX) with the agent's continuous best response;
  polish: random restarts + Nelder-Mead over (s00, s01, sX), best response refined on the action table.

Run: python -I notas/h79r1_knife2o_check.py verify -0.188,-0.2639,0.4111 [name=value ...]
     python -I notas/h79r1_knife2o_check.py polish 7,300 [name=value ...]          (seed, starts)
"""
import os
import runpy
import sys

import numpy as np
from scipy.optimize import minimize, minimize_scalar

task, spec = sys.argv[1], sys.argv[2]
sys.argv = ["x"] + sys.argv[3:]
m = runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), "h79r1_knife2o.py"), run_name="lib")
P, fns, V, u, uinv, Hbar, knife, chi, xonly, tables, cfloor = (m[k] for k in (
    "P", "fns", "V", "u", "uinv", "Hbar", "knife", "chi", "xonly", "tables", "cfloor"))
ks = [k for k in knife() if k[1] < 0 and k[2] > 0]
P["beta"] = ks[0][0]
vb = P["vbar"]
w0 = uinv(vb)
Hb = Hbar()
PiStar = float(xonly(0.0)[0])
X = P["X"]


def verify(s):
    T = np.linspace(0, 40, 80001)
    DT = T[1] - T[0]

    def Phi(w, b):
        if b <= P["t0"]:
            return 0.0
        t = T[T <= b]
        integ = P["g"] * chi(t) * np.exp(t) * np.logaddexp(0.0, -(w - w0) * np.exp(P["lam"] * t))
        return float(np.sum(0.5 * (integ[1:] + integ[:-1])) * DT)

    def EU(b):
        f = fns(b)
        return float(f["q"] * (u(s[0]) - Phi(s[0], b)) + f["p"] * (u(s[1]) - Phi(s[1], b))
                     + f["PX"] * (u(s[2]) - Phi(s[2], b)) - V(b))

    Bs = np.concatenate([np.linspace(-40, -1, 400), np.linspace(-1, 1, 4001), np.linspace(1, 15, 1400)])
    E = np.array([EU(b) for b in Bs])
    j = int(np.argmax(E))
    res = minimize_scalar(lambda b: -EU(b), bounds=(Bs[max(j - 2, 0)], Bs[min(j + 2, len(Bs) - 1)]),
                          method="bounded", options=dict(xatol=1e-10))
    fb = fns(res.x)
    val = float(X * fb["PX"] - (fb["q"] * s[0] + fb["p"] * s[1] + fb["PX"] * s[2]))
    print(f"beta={P['beta']:.6f} Pi*={PiStar:.8f} Hbar={Hb:.8f}")
    print(f"contract {s}: best response b*={res.x:.6f}, EU(b*)={-res.fun:.8f} (PC slack {-res.fun - Hb:+.3e}), "
          f"principal {val:.8f} (excess {val - PiStar:+.3e})")


def polish(seed, nstart):
    _, Bs, f, H_tab = tables()
    c = cfloor()

    def evaluate(s):
        Hs = H_tab(np.asarray(s, float))
        EU = f["q"] * Hs[0] + f["p"] * Hs[1] + f["PX"] * Hs[2]
        k = int(np.argmax(EU))
        if k == 0 or k == len(Bs) - 1:
            return -np.inf, np.nan, -np.inf
        b1, b2, b3 = Bs[k - 1], Bs[k], Bs[k + 1]
        e1, e2, e3 = EU[k - 1], EU[k], EU[k + 1]
        den = (b1 - b2) * (b1 - b3) * (b2 - b3)
        A_ = (b3 * (e2 - e1) + b2 * (e1 - e3) + b1 * (e3 - e2)) / den
        B_ = (b3 ** 2 * (e1 - e2) + b2 ** 2 * (e3 - e1) + b1 ** 2 * (e2 - e3)) / den
        bs = float(np.clip(-B_ / (2 * A_), b1, b3)) if A_ < 0 else b2
        eus = float(e2 + A_ * (bs - b2) ** 2 + (2 * A_ * b2 + B_) * (bs - b2)) if A_ < 0 else float(e2)
        fb = fns(bs)
        return float(X * fb["PX"] - (fb["q"] * s[0] + fb["p"] * s[1] + fb["PX"] * s[2])), bs, eus

    def obj(z):
        val, bs, eus = evaluate(np.maximum(z, c))
        if not np.isfinite(val):
            return 1e3
        return -(val - 1e3 * max(0.0, Hb - eus) - 1e3 * float(np.sum(np.maximum(c - z, 0))))

    rng = np.random.default_rng(seed)
    best = -np.inf
    for it in range(nstart):
        z0 = np.array([rng.uniform(c, 2.0), rng.uniform(c, 2.0), rng.uniform(c, 3.0)])
        res = minimize(obj, z0, method="Nelder-Mead", options=dict(maxfev=800, xatol=1e-7, fatol=1e-10))
        s = np.maximum(res.x, c)
        val, bs, eus = evaluate(s)
        if eus >= Hb - 1e-7 and val > best:
            best = val
            print(f"start {it}: value {val:.7f} (excess {val - PiStar:+.2e}) s={np.round(s, 4)} a'={bs:.4f}",
                  flush=True)
    print(f"done: best excess {best - PiStar:+.3e}; Pi*={PiStar:.7f}", flush=True)


if task == "verify":
    verify([float(v) for v in spec.split(",")])
else:
    sd, ns = (int(v) for v in spec.split(","))
    polish(sd, ns)
