"""H79-R1, note section 28: two-outcome cliff model (one wall, a constraint at infinity).

Outcomes x = 0 (cells (0,0), (0,1), split by the signal y) and x = X.
  P0(b) = L(kL (b + sh)), L the logistic 1/(1 + e^t);  PX = 1 - P0;
  r(b) = q/P0 = 1 / (1 + ((1 - r0)/r0) e^{beta b + c3 b^3})   (beta > 0: r decreasing);
  u(w) = -e^{-w};  V'(b) = A [S((b - b_lo)/tau) - S((b - b_hi)/tau)] > 0 (a plateau, S logistic);
  H(w, b) = u(w) - V(b) - Phi(w, b),
  Phi(w, b) = g int_0^b chi(t) e^t log(1 + e^{-(w - w0) e^{lam t}}) dt, chi a smoothstep from t0 to t1.
With kL <= 1, P0(b) Phi(w0, b) stays bounded away from 0 as b -> inf: paying s(0,1) <= w0 deters the far
actions (the wall), paying s(0,1) > w0 does not (the far limit is then L = u(sX) - V_inf - Phi(sX, inf)).
The mass of (0,0) dies superexponentially, so s(0,0) is free at infinity.

Hbar is chosen so that the x-only contract on the wall (u0 = vbar) implements a = 0.  At fixed a' < t0
(where Phi and Phi_b vanish) the relaxed problems are convex programs in utilities:
  x-only: u0 is pinned, u0 = phi(a') = Hbar + V(a') - PX V'(a')/|P0'(a')|, uX = u0 + V'/|P0'|;
    W_x: feasible iff phi(a') <= vbar;   R_x: feasible iff V'(a')/(V_inf - V(a')) <= |P0'/P0|(a');
  y: W_y adds u(0,1) <= vbar;  R_y adds L <= EU(a') (participation may be slack).
The knife: beta is tuned so that the y-world family on the wall is stationary at a' = 0.

The minimum pay c = w0 - cf binds every contract, the dominating ones included (InClass); with cf small and
r0 small the far escape of section 28.5 is blocked (section 28.6).

Run: python -I notas/h79r1_knife2o.py [name=value ...]   (mode=conv | brute)
Candidate of section 28.6: vshape=2 tau=0.15 t0=0.8 t1=1.1 b_hi=1.2 kL=0.5 kap=0.7 sh=0.0 X=1.0 A=0.08
  vbar=-1.3 c3=0.02 a_lo=-6 cf=0.01 r0=0.05 mode=brute ngrid=121 wtop=3.0
"""
import math
import sys

import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar

P = dict(kL=1.0, sh=0.0, X=2.0, A=0.2, tau=0.15, b_lo=-1.0, b_hi=1.0, vbar=-1.5, r0=0.5, c3=1.0, beta=0.5,
         g=6.0, lam=2.0, t0=1.0, t1=1.5, ngrid=81, mode=0, vshape=0, kap=1.5, a_lo=-2.0, cf=99.0)
# cf: the minimum pay is c = w0 - cf (InClass: every contract pays in [c, d + x]; d is taken large)
MODES = {"conv": 1, "brute": 2, "dense": 3}
for arg in sys.argv[1:]:
    k_, v_ = arg.split("=")
    P[k_] = MODES[v_] if k_ == "mode" and v_ in MODES else float(v_)

u = lambda w: -np.exp(-w)
uinv = lambda v: -np.log(-v)
cst = lambda v: -np.log(-v)          # wage that delivers utility v (the principal's cost)
cfloor = lambda: float(uinv(P["vbar"])) - P["cf"]          # the minimum pay c
ufloor = lambda: max(float(u(cfloor())), -60.0)           # its utility (-60: no floor)


def fns(b):
    b = np.asarray(b, float)
    z = P["kL"] * (b + P["sh"])
    L = 1.0 / (1.0 + np.exp(z))
    P0, dP0 = L, -P["kL"] * L * (1 - L)
    e = (1 - P["r0"]) / P["r0"] * np.exp(np.clip(P["beta"] * b + P["c3"] * b ** 3, -700, 700))
    r = 1.0 / (1.0 + e)
    dr = -r * (1 - r) * (P["beta"] + 3 * P["c3"] * b ** 2)
    return dict(P0=P0, dP0=dP0, PX=1 - P0, dPX=-dP0, q=r * P0, dq=dr * P0 + r * dP0,
                p=(1 - r) * P0, dp=-dr * P0 + (1 - r) * dP0)


def _S(t):
    return 0.5 * (1.0 + np.tanh(0.5 * t))          # logistic, increasing


def _sp(t):
    return np.logaddexp(0.0, t)                      # softplus, the primitive of _S


_VT = {}


def _ramp_dV(b):
    if P["vshape"] == 2:          # logistic rise through 0 (V'(0) = A), plateau 2A until b_hi, cut
        return 2 * P["A"] * _S(P["kap"] * b) * _S((P["b_hi"] - b) / P["tau"])
    return P["A"] * np.exp(P["kap"] * b) * _S((P["b_hi"] - b) / P["tau"])


def _ramp_table():
    key = (P["A"], P["kap"], P["b_hi"], P["tau"], P["vshape"])
    if _VT.get("key") != key:
        bb = np.linspace(-25.0, 45.0, 140001)
        d = _ramp_dV(bb)
        _VT.update(key=key, b=bb, V=np.concatenate([[0.0], np.cumsum(0.5 * (d[1:] + d[:-1]) * (bb[1] - bb[0]))]))
    return _VT


def dV(b):
    """vshape 0: plateau, about A on [b_lo, b_hi]; vshape 1: ramp A e^{kap b}, cut after b_hi;
    vshape 2: logistic rise 2A S(kap b), cut after b_hi."""
    b = np.asarray(b, float)
    if P["vshape"] in (1, 2):
        return _ramp_dV(b)
    return P["A"] * (_S((b - P["b_lo"]) / P["tau"]) - _S((b - P["b_hi"]) / P["tau"]))


def V(b):
    b = np.asarray(b, float)
    if P["vshape"] in (1, 2):
        t = _ramp_table()
        return np.interp(b, t["b"], t["V"])
    return P["A"] * P["tau"] * (_sp((b - P["b_lo"]) / P["tau"]) - _sp((b - P["b_hi"]) / P["tau"]))


def Vinf():
    if P["vshape"] in (1, 2):
        return float(_ramp_table()["V"][-1])
    return P["A"] * (P["b_hi"] - P["b_lo"])


def Hbar():
    f = fns(0.0)
    return P["vbar"] + f["PX"] * dV(0.0) / abs(f["dP0"]) - V(0.0)


# ---------------- x-only (closed form) ----------------
def xonly(a):
    f = fns(a)
    spread = dV(a) / np.abs(f["dP0"])
    u0 = Hbar() + V(a) - f["PX"] * spread
    uX = u0 + spread
    ok = (uX < 0) & (u0 >= ufloor())
    val = P["X"] * f["PX"] - (f["P0"] * cst(np.where(ok, u0, -1.0)) + f["PX"] * cst(np.where(ok, uX, -1.0)))
    Rfeas = dV(a) / (Vinf() - V(a)) <= np.abs(f["dP0"] / f["P0"])
    return np.where(ok, val, -np.inf), u0, uX, Rfeas


# ---------------- y family on the wall ----------------
def y_wall(a, u01):
    f = fns(a)
    r0_ = Hbar() + V(a) - f["p"] * u01
    r1_ = dV(a) - f["dp"] * u01
    det = f["q"] * f["dPX"] - f["PX"] * f["dq"]
    u00 = (r0_ * f["dPX"] - f["PX"] * r1_) / det
    uX = (f["q"] * r1_ - f["dq"] * r0_) / det
    ok = (u00 < 0) & (uX < 0) & (u01 < 0)
    val = P["X"] * f["PX"] - (f["q"] * cst(np.where(ok, u00, -1.0)) + f["p"] * cst(np.where(ok, u01, -1.0))
                              + f["PX"] * cst(np.where(ok, uX, -1.0)))
    return np.where(ok, val, -np.inf), u00, uX


def knife():
    vb = P["vbar"]
    h = 1e-5

    def slope(beta):
        P["beta"] = beta
        return (y_wall(h, vb)[0] - y_wall(-h, vb)[0]) / (2 * h)

    grid = np.geomspace(0.001, 40.0, 500)
    vals = [slope(b) for b in grid]
    roots = [brentq(slope, grid[i], grid[i + 1]) for i in range(len(grid) - 1)
             if np.isfinite(vals[i]) and np.isfinite(vals[i + 1]) and vals[i] * vals[i + 1] < 0]
    out = []
    for bt in roots:
        P["beta"] = bt
        hh = 1e-4
        F = lambda a, v: float(y_wall(a, v)[0])
        f0 = F(0, vb)
        Faa = (F(hh, vb) - 2 * f0 + F(-hh, vb)) / hh ** 2
        Fv = (f0 - F(0, vb - hh)) / hh              # > 0: the principal wants u01 above the wall
        out.append((bt, Faa, Fv))
    return out


# ---------------- convex programs at fixed a' (y world) ----------------
def y_region(a, reg):
    f = {k: float(v) for k, v in fns(a).items()}
    pr = np.array([f["q"], f["p"], f["PX"]])
    dpr = np.array([f["dq"], f["dp"], f["dPX"]])
    Va, dVa, Hb, vb = float(V(a)), float(dV(a)), Hbar(), P["vbar"]
    cons = [dict(type="ineq", fun=lambda u: pr @ u - Va - Hb),
            dict(type="eq", fun=lambda u: dpr @ u - dVa)]
    if reg.endswith("x"):
        cons.append(dict(type="eq", fun=lambda u: u[0] - u[1]))
    if reg.startswith("W"):
        cons.append(dict(type="ineq", fun=lambda u: vb - u[1]))
    else:
        # the far limit when s(0,1) > w0: H(sX, inf) = u(sX) - V_inf - Phi(sX, inf)
        cons.append(dict(type="ineq",
                         fun=lambda u: (pr @ u - Va) - (u[2] - Vinf() - min(Phi_inf(float(cst(u[2]))), 1e6))))
        cons.append(dict(type="ineq", fun=lambda u: u[1] - vb))    # R: s(0,1) above the cliff
    cost = lambda u: float(pr @ cst(u))
    best = (-np.inf, None)
    for u_init in ([vb, vb, -0.4], [vb - 0.5, vb + 0.3, -0.5], [vb - 1.5, -0.6, -0.7], [-0.5, -0.5, -0.3]):
        sol = minimize(cost, np.array(u_init, float), method="SLSQP", constraints=cons,
                       bounds=[(ufloor(), -1e-6)] * 3, options=dict(maxiter=600, ftol=1e-13))
        viol = max([0.0] + [-c_["fun"](sol.x) for c_ in cons if c_["type"] == "ineq"]
                   + [abs(c_["fun"](sol.x)) for c_ in cons if c_["type"] == "eq"])
        if viol > 1e-7:
            continue
        val = P["X"] * f["PX"] - sol.fun
        if val > best[0]:
            best = (val, sol.x)
    return best


# ---------------- global tables ----------------
T = np.linspace(0, 30, 6001)
DT = T[1] - T[0]


def chi(t):
    z = np.clip((t - P["t0"]) / (P["t1"] - P["t0"]), 0, 1)
    return z * z * z * (10 - 15 * z + 6 * z * z)


def Phi_inf(w):
    """Phi(w, +inf): finite for w > w0, +inf for w <= w0."""
    w0 = uinv(P["vbar"])
    if w <= w0:
        return np.inf
    integ = P["g"] * chi(T) * np.exp(T) * np.logaddexp(0.0, -(w - w0) * np.exp(P["lam"] * T))
    return float(np.sum(0.5 * (integ[1:] + integ[:-1])) * DT)


def tables():
    w0 = uinv(P["vbar"])
    Bneg = np.linspace(-8, -0.0025, 400)
    B = np.concatenate([Bneg, T])
    sel = np.concatenate([np.arange(len(Bneg)), len(Bneg) + np.where(T <= 4)[0][::2],
                          len(Bneg) + np.where(T > 4)[0][::10]])

    def Phi_tab(ws):
        ws = np.asarray(ws, float)[:, None]
        zz = (ws - w0) * np.exp(P["lam"] * T)[None, :]
        integ = P["g"] * chi(T)[None, :] * np.exp(T)[None, :] * np.logaddexp(0.0, -zz)
        cum = np.concatenate([np.zeros((ws.shape[0], 1)),
                              np.cumsum(0.5 * (integ[:, 1:] + integ[:, :-1]) * DT, axis=1)], axis=1)
        return np.concatenate([np.zeros((ws.shape[0], len(Bneg))), cum], axis=1)[:, sel]

    Bs = B[sel]
    Vb = V(Bs)

    def H_tab(ws):
        ws = np.asarray(ws, float)
        return u(ws)[:, None] - Vb[None, :] - Phi_tab(ws)

    return w0, Bs, fns(Bs), H_tab


def best_resp(EUm):
    i = np.argmax(EUm, axis=1)
    m = EUm[np.arange(EUm.shape[0]), i].copy()
    m[(i == 0) | (i == EUm.shape[1] - 1)] = -np.inf       # supremum not attained: no best response
    return i, m


def main():
    vb, Hb = P["vbar"], Hbar()
    f0 = fns(0.0)
    PiStar = float(xonly(0.0)[0])
    print(f"Hbar={Hb:.5f}  Pi*={PiStar:.6f}  P0(0)={float(f0['P0']):.3f}  l0(0)={float(f0['dP0'] / f0['P0']):.3f}  "
          f"V'(0)/(V_inf-V(0))={float(dV(0.0) / (Vinf() - V(0.0))):.3f}")
    # far first best: with y the far actions can be implemented at (almost) first-best cost, because
    # q = r P0 dies faster than P0 (the cell (0,0) is an almost perfect signal of 'not far')
    w0_ = uinv(vb)
    gfar = lambda w: float(u(w)) - Vinf() - min(Phi_inf(w), 1e6) - Hb
    w_far = brentq(gfar, w0_ + 1e-9, 20.0) if gfar(20.0) > 0 > gfar(w0_ + 1e-9) else np.nan
    print(f"far first best: wage {w_far:.4f}, value {P['X'] - w_far:.6f} (excess {P['X'] - w_far - PiStar:+.4f})")
    a_top = P["t0"] - 0.005          # the first-order families ignore Phi: only valid for a' < t0
    a_g = np.round(np.arange(P["a_lo"], a_top, 0.005), 10)
    val, u0, uX, Rf = xonly(a_g)
    Wf = u0 <= vb + 1e-12
    ar = a_g[np.argmax(val)]
    print(f"x-only relaxed argmax a_r={ar:.3f} (value {val.max():.6f}); "
          f"W_x best {val[Wf].max():.6f} at a'={a_g[Wf][np.argmax(val[Wf])]:.3f}; "
          + (f"R_x best {val[Rf].max():.6f} at a'={a_g[Rf][np.argmax(val[Rf])]:.3f} "
             f"(R_x feasible for a' <= {a_g[Rf].max():.3f})" if Rf.any() else "R_x infeasible on [-2, t0)"))
    ks = knife()
    good = [k for k in ks if k[1] < 0 and k[2] > 0]
    for bt, Faa, Fv in ks:
        print(f"  knife beta={bt:.4f}: Pi_y''(0)={Faa:.4f}  dPi_y/du01 at the wall={Fv:.4f}")
    if not good:
        print("no admissible knife")
        return
    P["beta"] = good[0][0]
    print(f"using beta={P['beta']:.4f}")
    # global diagnostics of the incumbent
    w0, Bs, f, H_tab = tables()
    sX = uinv(vb + float(dV(0.0) / abs(f0["dP0"])))
    Hs = H_tab([w0, sX])
    EU = f["P0"] * Hs[0] + f["PX"] * Hs[1]
    i0 = np.argmin(np.abs(Bs))
    far = np.abs(Bs) >= 0.3
    Hup = H_tab([w0 + 1e-6])[0]
    EUup = f["q"] * Hs[0] + f["p"] * Hup + f["PX"] * Hs[1]
    print(f"incumbent: s0=w0={w0:.4f} sX={sX:.4f} EU(0)={EU[i0]:.5f} argmax b={Bs[np.argmax(EU)]:.3f} "
          f"slack(|b|>=0.3)={EU[i0] - EU[far].max():.5f} EU(30)={EU[-1]:.4f}; "
          f"far limit with s01=w0+: margin {EUup[-1] - EU[i0]:+.4f}")
    if P["mode"] == 1:
        for reg in ("R_x", "W_y", "R_y"):
            best = (-np.inf, None, None)
            a_list = np.unique(np.round(np.concatenate([np.arange(P["a_lo"], a_top, 0.025),
                                                        np.arange(-0.1, 0.1, 0.002)]), 10))
            for a in a_list:
                v, x = y_region(a, reg)
                if v > best[0]:
                    best = (v, a, x)
            if best[2] is None:
                print(f"  {reg}: infeasible on the a' grid")
            else:
                print(f"  {reg}: best {best[0]:.6f} (excess {best[0] - PiStar:+.2e}) at a'={best[1]:.3f} "
                      f"wages={np.round(cst(best[2]), 4)}")
    if P["mode"] == 2:
        n = int(P["ngrid"])
        wlo = max(-1.5, cfloor())
        whi = sX + P.get("wtop", 1.0)
        wg = np.unique(np.concatenate([np.linspace(wlo, whi, n), [w0, sX]]))
        print(f"minimum pay c={cfloor():.4f} (w0={w0:.4f}); wage grid [{wlo:.4f}, {whi:.4f}]")
        Hw = H_tab(wg)
        X = P["X"]
        best = (-1e9, None)
        for i in range(len(wg)):
            EUm = (f["P0"] * Hw[i])[None, :] + f["PX"][None, :] * Hw
            k, m = best_resp(EUm)
            v = X * f["PX"][k] - (f["P0"][k] * wg[i] + f["PX"][k] * wg)
            v = np.where(m >= Hb - 1e-9, v, -1e9)
            l = np.argmax(v)
            if v[l] > best[0]:
                best = (v[l], (wg[i], wg[l], Bs[k[l]]))
        print(f"x-only brute force: best {best[0]:.6f} at (s0,sX,a')={tuple(round(float(t), 4) for t in best[1])}; "
              f"excess {best[0] - PiStar:+.2e}")
        best = (-1e9, None)
        bestfar = (-1e9, None)          # the best contract implementing a' >= 0.5 (away from the knife)
        for i in range(len(wg)):
            for j in range(len(wg)):
                EUm = (f["q"] * Hw[i] + f["p"] * Hw[j])[None, :] + f["PX"][None, :] * Hw
                k, m = best_resp(EUm)
                v = X * f["PX"][k] - (f["q"][k] * wg[i] + f["p"][k] * wg[j] + f["PX"][k] * wg)
                v = np.where(m >= Hb - 1e-9, v, -1e9)
                l = np.argmax(v)
                if v[l] > best[0]:
                    best = (v[l], (wg[i], wg[j], wg[l], Bs[k[l]]))
                vf = np.where(Bs[k] >= 0.5, v, -1e9)
                l = np.argmax(vf)
                if vf[l] > bestfar[0]:
                    bestfar = (vf[l], (wg[i], wg[j], wg[l], Bs[k[l]]))
        print(f"y brute force: best {best[0]:.6f} at (s00,s01,sX,a')="
              f"{tuple(round(float(t), 4) for t in best[1])}; excess {best[0] - PiStar:+.2e}")
        if bestfar[1] is not None:
            print(f"y brute force, a' >= 0.5: best {bestfar[0]:.6f} at (s00,s01,sX,a')="
                  f"{tuple(round(float(t), 4) for t in bestfar[1])}; excess {bestfar[0] - PiStar:+.2e}")


if __name__ == "__main__":
    main()
