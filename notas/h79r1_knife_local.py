"""H79-R1, note section 27.4: local test of the one-wall knife edge.

Reduced model (only what matters near the action a = 0):
  cells (0,0) with prob q(b), (0,1) with prob p(b), X with prob PX(b) = 1 - P0(b), P0 = p + q;
  agent near a: H(w, b) = u(w) - V(b), u(w) = -exp(-w); principal risk neutral.
The far actions only impose a wall on the cell (0,1): v01 <= vbar (its cliff mass makes the far
actions jump above a as soon as its pay exceeds the cliff); the cell (0,0) has no wall.

x-only world: v0 <= vbar.  At v0 = vbar, participation and the first-order condition pin (a', vX).
y world: v01 = vbar - d (d >= 0), free v00, vX, a'.  Knife: tune the split slope beta so that
dPi_y/da' = 0 at a' = 0.  A local counterexample needs Pi_y''(0) < 0, the x-only wall binding
(the value falls when v0 leaves the wall) and the maximum of Pi_y(a', d) at (0, 0).

Run: python -I notas/h79r1_knife_local.py
"""
import math

import numpy as np
from scipy.optimize import brentq


def make(params):
    k, X, kap, m, r0, beta, vbar = (params[n] for n in
                                    ("k", "X", "kap", "m", "r0", "beta", "vbar"))
    P0 = lambda b: 1.0 / (1.0 + math.exp(k * b))
    dP0 = lambda b: -k * math.exp(k * b) / (1.0 + math.exp(k * b)) ** 2
    r = lambda b: r0 * math.exp(-beta * b) / (1 - r0 + r0 * math.exp(-beta * b))

    def dr(b, h=1e-6):
        return (r(b + h) - r(b - h)) / (2 * h)

    q = lambda b: r(b) * P0(b)
    dq = lambda b: dr(b) * P0(b) + r(b) * dP0(b)
    p = lambda b: (1 - r(b)) * P0(b)
    dp = lambda b: -dr(b) * P0(b) + (1 - r(b)) * dP0(b)
    PX = lambda b: 1 - P0(b)
    dPX = lambda b: -dP0(b)
    V = lambda b: kap * b + 0.5 * m * b * b
    dV = lambda b: kap + m * b
    vX0 = (dV(0) - dP0(0) * vbar) / dPX(0)
    Hbar = P0(0) * vbar + PX(0) * vX0 - V(0)
    return dict(P0=P0, dP0=dP0, q=q, dq=dq, p=p, dp=dp, PX=PX, dPX=dPX,
                V=V, dV=dV, vbar=vbar, vX0=vX0, Hbar=Hbar, X=X)


def cost(v):
    return -math.log(-v)


def Pi_y(M, a, d=0.0):
    q, dq, p, dp, PX, dPX = M["q"](a), M["dq"](a), M["p"](a), M["dp"](a), M["PX"](a), M["dPX"](a)
    v01 = M["vbar"] - d
    A = np.array([[q, PX], [dq, dPX]])
    rhs = np.array([M["Hbar"] + M["V"](a) - p * v01, M["dV"](a) - dp * v01])
    v00, vX = np.linalg.solve(A, rhs)
    if v00 >= 0 or vX >= 0:
        return float("nan")
    return PX * M["X"] - (q * cost(v00) + p * cost(v01) + PX * cost(vX))


def Pi_x_off_wall(M, d):
    v0 = M["vbar"] - d

    def g(a):
        vX = (M["dV"](a) - M["dP0"](a) * v0) / M["dPX"](a)
        return M["P0"](a) * v0 + M["PX"](a) * vX - M["V"](a) - M["Hbar"]

    a = brentq(g, -1.5, 1.5)
    vX = (M["dV"](a) - M["dP0"](a) * v0) / M["dPX"](a)
    return M["PX"](a) * M["X"] - (M["P0"](a) * cost(v0) + M["PX"](a) * cost(vX))


def derivs(f, h=1e-4):
    f0, fp, fm = f(0.0), f(h), f(-h)
    return f0, (fp - fm) / (2 * h), (fp - 2 * f0 + fm) / h / h


def knives(base):
    def d1(beta):
        M = make(dict(base, beta=beta))
        return derivs(lambda a: Pi_y(M, a))[1]

    betas = np.linspace(-6, 6, 241)
    vals = [d1(b) for b in betas]
    out = []
    for i in range(len(betas) - 1):
        if np.isfinite(vals[i]) and np.isfinite(vals[i + 1]) and vals[i] * vals[i + 1] < 0:
            bt = brentq(d1, betas[i], betas[i + 1])
            M = make(dict(base, beta=bt))
            f0, f1, f2 = derivs(lambda a: Pi_y(M, a))
            wall = (Pi_x_off_wall(M, 0.0) - Pi_x_off_wall(M, 1e-3)) / 1e-3
            l00, l01 = M["dq"](0) / M["q"](0), M["dp"](0) / M["p"](0)
            out.append((bt, M, f0, f2, wall, l00, l01))
    return out


if __name__ == "__main__":
    cases = [dict(k=1.0, X=2.0, kap=0.1, m=3.0, r0=0.5, vbar=-1.5),
             dict(k=1.0, X=2.0, kap=0.1, m=1.0, r0=0.5, vbar=-1.2),
             dict(k=1.0, X=2.0, kap=0.1, m=1.0, r0=0.5, vbar=-1.0),
             dict(k=1.0, X=2.0, kap=0.1, m=0.5, r0=0.5, vbar=-0.8)]
    for base in cases:
        for bt, M, f0, f2, wall, l00, l01 in knives(dict(base, beta=0.0)):
            if wall <= 0 or l01 <= l00:
                continue
            best, arg = -1e18, None
            for a in np.linspace(-0.3, 0.3, 121):
                for d in np.linspace(0.0, 0.3, 61):
                    v = Pi_y(M, a, d)
                    if np.isfinite(v) and v > best:
                        best, arg = v, (a, d)
            print(f"vbar={base['vbar']:5.2f} m={base['m']:3.1f} beta={bt:6.3f} "
                  f"l00={l00:6.3f} l01={l01:6.3f} wallSlope={wall:7.4f} Pi''={f2:8.3f} "
                  f"Pi={f0:.6f} gridMax={best:.6f} at a'={arg[0]:+.3f} d={arg[1]:.3f}")
