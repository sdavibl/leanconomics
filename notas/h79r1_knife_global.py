"""H79-R1, note section 28: full cliff model and a brute-force global test of the knife edge.

Full model (all actions b in R, a = 0):
  cells (0,0) prob q(b), (0,1) prob p(b), X prob PX(b) = 1 - P0(b);  P0(b) = 1/(1+e^b);
  split r(b) = q/P0 = r0 e^{-beta b} / (1 - r0 + r0 e^{-beta b})  (strictly decreasing: footnote 21);
  agent H(w, b) = u(w) - V(b) - Phi(w, b), u(w) = -e^{-w};
  V'(b) = A exp(-(b - mu)^2 / (2 tau^2)) > 0  (V'(0) = kappa, V''(0) = m);
  Phi(w, b) = g int_0^b chi(t) e^t log(1 + exp(-(w - w0) e^{lam t})) dt  (convex, decreasing in w,
  increasing in b; chi a smooth step from 0 at t0 to 1 at t1);  principal risk neutral.
At w = w0 the cliff mass of the cell (0,1) gives p(b) Phi(w0, b) -> K1 ~ g ln 2; above w0 Phi stays
bounded; below w0 it explodes like e^{(1+lam) b}.

Steps:
  1. tune beta so that the reduced y-world value has zero slope at a = 0 (knife);
  2. check the x-only contract (s0 = w0, sX from the first-order condition): a = 0 is the agent's
     best response with a uniform slack away from 0, and the far conditions hold;
  3. brute force over x-only contracts (s0, sX) and over y contracts (s00, s01, sX): best principal
     value subject to agent utility >= Hbar, with the agent's best response on a fine action grid.

Run: python -I notas/h79r1_knife_global.py
"""
import math
import sys

import numpy as np
from scipy.optimize import brentq

# ---------------- parameters ----------------
P = dict(X=2.0, kappa=0.1, m=1.0, tau=0.17, r0=0.5, vbar=-1.0,
         g=1.0, lam=2.0, t0=1.5, t1=2.0)
for arg in sys.argv[1:]:  # overrides such as X=0.5
    k_, v_ = arg.split("=")
    P[k_] = float(v_)
P["mu"] = P["m"] / P["kappa"] * P["tau"] ** 2
P["A"] = P["kappa"] * math.exp(P["mu"] ** 2 / (2 * P["tau"] ** 2))
W0 = -math.log(-P["vbar"])  # wage at the wall


def P0(b):
    return 1.0 / (1.0 + np.exp(b))


def dP0(b):
    e = np.exp(b)
    return -e / (1.0 + e) ** 2


def r_split(b, beta):
    e = P["r0"] * np.exp(-beta * b)
    return e / (1 - P["r0"] + e)


def dV(b):
    return P["A"] * np.exp(-(b - P["mu"]) ** 2 / (2 * P["tau"] ** 2))


def V(b):
    # V(0) = 0
    from scipy.special import erf
    s = P["tau"] * math.sqrt(2)
    c = P["A"] * P["tau"] * math.sqrt(math.pi / 2)
    return c * (erf((b - P["mu"]) / s) - erf((0 - P["mu"]) / s))


def chi(t):
    z = np.clip((t - P["t0"]) / (P["t1"] - P["t0"]), 0, 1)
    return z * z * z * (10 - 15 * z + 6 * z * z)


u = lambda w: -np.exp(-w)
uinv = lambda v: -np.log(-v)

# action grid (fine near a, coarse far away); Phi integrated on a fine uniform t grid
T = np.linspace(0, 30, 6001)
DT = T[1] - T[0]
B_NEG = np.linspace(-8, -0.0001, 400)
B = np.concatenate([B_NEG, T])


def Phi_table(ws):
    """Phi(w, b) for w in ws (vector) and b in B: shape (len(ws), len(B))."""
    ws = np.asarray(ws, dtype=float)[:, None]
    z = (ws - W0) * np.exp(P["lam"] * T)[None, :]
    integrand = P["g"] * chi(T)[None, :] * np.exp(T)[None, :] * np.logaddexp(0.0, -z)
    cum = np.concatenate([np.zeros((ws.shape[0], 1)),
                          np.cumsum(0.5 * (integrand[:, 1:] + integrand[:, :-1]) * DT, axis=1)],
                         axis=1)
    return np.concatenate([np.zeros((ws.shape[0], len(B_NEG))), cum], axis=1)


def H_table(ws):
    ws = np.asarray(ws, dtype=float)
    return u(ws)[:, None] - V(B)[None, :] - Phi_table(ws)


# ---------------- step 1: knife ----------------
def reduced_Pi_y(a, beta, vX0, Hbar):
    """y world near a: v01 = vbar, solve (v00, vX) from participation + first-order condition."""
    P0a, dP0a = P0(a), dP0(a)
    ra = r_split(a, beta)
    h = 1e-6
    dra = (r_split(a + h, beta) - r_split(a - h, beta)) / (2 * h)
    q, dq = ra * P0a, dra * P0a + ra * dP0a
    p, dp = (1 - ra) * P0a, -dra * P0a + (1 - ra) * dP0a
    PX, dPX = 1 - P0a, -dP0a
    vb = P["vbar"]
    M = np.array([[q, PX], [dq, dPX]])
    rhs = np.array([Hbar + V(a) - p * vb, dV(a) - dp * vb])
    v00, vX = np.linalg.solve(M, rhs)
    return PX * P["X"] - (q * uinv(v00) + p * uinv(vb) + PX * uinv(vX))


def calibrate():
    vX0 = (dV(0.0) - dP0(0.0) * P["vbar"]) / (-dP0(0.0))
    Hbar = P0(0.0) * P["vbar"] + (1 - P0(0.0)) * vX0 - V(0.0)

    def slope(beta, h=1e-4):
        return (reduced_Pi_y(h, beta, vX0, Hbar) - reduced_Pi_y(-h, beta, vX0, Hbar)) / (2 * h)

    grid = np.linspace(0.05, 6, 120)
    vals = [slope(b) for b in grid]
    roots = [brentq(slope, grid[i], grid[i + 1]) for i in range(len(grid) - 1)
             if vals[i] * vals[i + 1] < 0]
    return vX0, Hbar, roots


# ---------------- steps 2-3 ----------------
def best_response(EU):
    """EU: (n, nB). Returns argmax index per row and the max; the max is set to -inf when it sits
    on an edge of the action grid (then the supremum over A = R is not attained: no best
    response, so the contract implements nothing)."""
    i = np.argmax(EU, axis=1)
    m = EU[np.arange(EU.shape[0]), i].copy()
    edge = (i == 0) | (i == EU.shape[1] - 1)
    m[edge] = -np.inf
    return i, m


def main():
    vX0, Hbar, roots = calibrate()
    sX0 = uinv(vX0)
    print(f"w0={W0:.4f} sX={sX0:.4f} vX={vX0:.4f} Hbar={Hbar:.4f} V_inf={V(60.0):.4f} "
          f"knife beta roots={['%.4f' % r for r in roots]}")
    if not roots:
        sys.exit("no knife")
    beta = roots[0]
    rB = r_split(B, beta)
    qB, pB, PXB = rB * P0(B), (1 - rB) * P0(B), 1 - P0(B)

    # step 2: the x-only contract
    Hs = H_table([W0, sX0])
    EU_s = P0(B) * Hs[0] + PXB * Hs[1]
    i0 = np.argmin(np.abs(B))
    far = np.abs(B) >= 0.3
    slack = EU_s[i0] - EU_s[far].max()
    Hinf_X = u(sX0) - V(60.0) - Phi_table([sX0])[0, -1]
    K1 = pB[-1] * Phi_table([W0])[0, -1]
    print(f"EU_s(0)={EU_s[i0]:.5f} argmax b={B[np.argmax(EU_s)]:.4f} slack(|b|>=0.3)={slack:.5f} "
          f"EU_s(b=30)={EU_s[-1]:.5f} H_inf(sX)={Hinf_X:.5f} K1~{K1:.4f}")
    print(f"wall: H_inf(sX) - EU_s(0) = {Hinf_X - EU_s[i0]:.5f} (must be > 0)")
    PiStar = PXB[i0] * P["X"] - (P0(0.0) * W0 + (1 - P0(0.0)) * sX0)
    print(f"Pi*={PiStar:.6f}")

    # wage grid containing w0 and sX exactly
    wg = np.unique(np.concatenate([np.linspace(-0.6, 1.6, 221), [W0, sX0]]))
    Hw = H_table(wg)
    print(f"wage grid {len(wg)} points, action grid {len(B)} points")

    # step 3a: x-only brute force
    best = (-1e9, None)
    for i, s0 in enumerate(wg):
        EU = P0(B)[None, :] * Hw[i][None, :] + PXB[None, :] * Hw
        k, m = best_response(EU)
        ok = m >= Hbar - 1e-9
        val = PXB[k] * P["X"] - (P0(B[k]) * s0 + PXB[k] * wg)
        val = np.where(ok, val, -1e9)
        j = np.argmax(val)
        if val[j] > best[0]:
            best = (val[j], (s0, wg[j], B[k[j]]))
    print(f"x-only brute force: best={best[0]:.6f} at (s0, sX, a')={best[1]}; "
          f"excess over Pi* = {best[0] - PiStar:+.2e}")
    h = 1e-4
    d2 = (reduced_Pi_y(h, beta, vX0, Hbar) - 2 * reduced_Pi_y(0.0, beta, vX0, Hbar)
          + reduced_Pi_y(-h, beta, vX0, Hbar)) / h / h
    print(f"knife: beta={beta:.4f} Pi_y''(0)={d2:.4f}")
    if P.get("noy", 0):
        return

    # step 3b: y brute force on a coarser wage grid and a thinned action grid
    wy = np.unique(np.concatenate([np.linspace(-0.6, 1.6, 67), [W0, sX0]]))
    sel = np.concatenate([np.arange(len(B_NEG)),
                          len(B_NEG) + np.where(T <= 4)[0][::2],
                          len(B_NEG) + np.where(T > 4)[0][::10]])
    Hy = H_table(wy)[:, sel]
    qS, pS, PXS, BS = qB[sel], pB[sel], PXB[sel], B[sel]
    print(f"y grid: {len(wy)} wages, {len(BS)} actions")
    bestY = (-1e9, None)
    top = []
    qB, pB, PXB, B_ = qS, pS, PXS, BS
    for i, s00 in enumerate(wy):
        base00 = qB[None, :] * Hy[i][None, :]
        for j, s01 in enumerate(wy):
            EU = base00 + pB[None, :] * Hy[j][None, :] + PXB[None, :] * Hy
            k, m = best_response(EU)
            ok = m >= Hbar - 1e-9
            val = PXB[k] * P["X"] - (qB[k] * s00 + pB[k] * s01 + PXB[k] * wy)
            val = np.where(ok, val, -1e9)
            l = np.argmax(val)
            if val[l] > bestY[0]:
                bestY = (val[l], (s00, s01, wy[l], B_[k[l]]))
            if val[l] > PiStar + 1e-6:
                top.append((val[l], s00, s01, wy[l], B_[k[l]]))
    print(f"y brute force: best={bestY[0]:.6f} at (s00, s01, sX, a')={bestY[1]}; "
          f"excess over Pi* = {bestY[0] - PiStar:+.2e}")
    top.sort(reverse=True)
    for t in top[:10]:
        print("  improving:", ["%.4f" % x for x in t])


if __name__ == "__main__":
    main()
