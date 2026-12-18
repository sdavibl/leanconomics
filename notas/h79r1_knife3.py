"""H79-R1, note section 28: three-outcome cliff model (knife edge with a constraint at infinity).

Outcomes x0 = 0 (cells (0,0), (0,1), split by the signal y), x1 (low output) and M (high output).
  P0(b) = (1 - theta) / (1 + e^b),  PM(b) = theta / (1 + e^{-kS b}),  P1 = 1 - P0 - PM;
  r(b) = q/P0 = 1 / (1 + ((1 - r0)/r0) e^{beta b + c3 b^3})  (strictly decreasing: footnote 21);
  far actions move the mass of x0 to x1, so they bring little output.
Agent H(w, b) = u(w) - V(b) - Phi(w, b), u(w) = -e^{-w}, V'(b) = A / cosh((b - mu)/tau) > 0,
Phi as in h79r1_knife_global.py (cliff at w0 = u^{-1}(vbar), starting at t0 > 0).
All functions of b are shifted by `sh` so that the x-only optimum at the wall sits at a = 0.

Pipeline (each step prints its check):
  1. x-only relaxed problem at the wall v0 = vbar: one-dimensional family in a'; choose sh;
  2. knife: tune beta so that the y-world family (v01 = vbar; free v00, v1, vM, a') is stationary;
     Hessian in (a', v00) negative definite; lowering v01 or v0 off the wall loses;
  3. the contract s: best response a = 0, slack away from 0, far limit, wall margin H_inf - EU;
  4. brute force over x-only contracts (s0, s1, sM) and y contracts (s00, s01, s1, sM).

Run: python -I notas/h79r1_knife3.py [name=value ...]
"""
import math
import sys

import numpy as np
from scipy.optimize import brentq, minimize_scalar

P = dict(theta=0.2, kS=4.0, cM=0.0, kL=1.0, x1=0.1, M=3.0, A=0.15, tau=0.6, mu=0.4, vbar=-1.0, r0=0.5,
         c3=1.0, g=2.0, lam=2.0, t0=1.0, t1=1.5, sh=0.0, beta=1.0, Hbar=None, noy=0, ngrid=41,
         cont=0, conv=0)
for arg in sys.argv[1:]:
    k_, v_ = arg.split("=")
    P[k_] = float(v_)

u = lambda w: -np.exp(-w)
uinv = lambda v: -np.log(-v)


def L(b):
    return 1.0 / (1.0 + np.exp(b))


def fns(b):
    """probabilities and first derivatives at actions b (model coordinates, shifted)."""
    z = b + P["sh"]
    th, kS = P["theta"], P["kS"]
    l = L(P["kL"] * z); dl = -P["kL"] * l * (1 - l)
    S = 1.0 / (1.0 + np.exp(-kS * (z + P["cM"]))); dS = kS * S * (1 - S)
    P0, dP0 = (1 - th) * l, (1 - th) * dl
    PM, dPM = th * S, th * dS
    P1, dP1 = 1 - P0 - PM, -dP0 - dPM
    # the split is centred at the implemented action (model coordinate b = 0)
    e = (1 - P["r0"]) / P["r0"] * np.exp(P["beta"] * b + P["c3"] * b ** 3)
    r = 1.0 / (1.0 + e)
    dr = -r * (1 - r) * (P["beta"] + 3 * P["c3"] * b ** 2)
    q, dq = r * P0, dr * P0 + r * dP0
    p, dp = (1 - r) * P0, -dr * P0 + (1 - r) * dP0
    return dict(q=q, dq=dq, p=p, dp=dp, P0=P0, dP0=dP0, P1=P1, dP1=dP1, PM=PM, dPM=dPM)


def dV(b):
    z = b + P["sh"]
    return P["A"] / np.cosh((z - P["mu"]) / P["tau"])


def V(b):
    z = b + P["sh"]
    return 2 * P["A"] * P["tau"] * np.arctan(np.exp((z - P["mu"]) / P["tau"]))


XS = dict(q=0.0, p=0.0, P0=0.0, P1=None, PM=None)


def outputs():
    return 0.0, P["x1"], P["M"]


# ---------------- step 1: x-only family at the wall ----------------
def xonly_at(a, v0, Hbar):
    f = fns(a)
    Mx = np.array([[f["P1"], f["PM"]], [f["dP1"], f["dPM"]]])
    rhs = np.array([Hbar + V(a) - f["P0"] * v0, dV(a) - f["dP0"] * v0])
    v1, vM = np.linalg.solve(Mx, rhs)
    if v1 >= 0 or vM >= 0:
        return -1e9, None
    x0, x1, xM = outputs()
    val = f["P1"] * x1 + f["PM"] * xM - (f["P0"] * uinv(v0) + f["P1"] * uinv(v1) + f["PM"] * uinv(vM))
    return val, (v1, vM)


def best_xonly(v0, Hbar, lo=-1.0, hi=1.0):
    res = minimize_scalar(lambda a: -xonly_at(a, v0, Hbar)[0], bounds=(lo, hi), method="bounded",
                          options=dict(xatol=1e-10))
    return res.x, -res.fun


# ---------------- step 2: y family ----------------
def y_at(a, v00, v01, Hbar):
    f = fns(a)
    Mx = np.array([[f["P1"], f["PM"]], [f["dP1"], f["dPM"]]])
    rhs = np.array([Hbar + V(a) - f["q"] * v00 - f["p"] * v01,
                    dV(a) - f["dq"] * v00 - f["dp"] * v01])
    v1, vM = np.linalg.solve(Mx, rhs)
    if v1 >= 0 or vM >= 0 or v00 >= 0 or v01 >= 0:
        return -1e9
    x0, x1, xM = outputs()
    return (f["P1"] * x1 + f["PM"] * xM
            - (f["q"] * uinv(v00) + f["p"] * uinv(v01) + f["P1"] * uinv(v1) + f["PM"] * uinv(vM)))


def main():
    vb = P["vbar"]
    Hbar = P["Hbar"] if P["Hbar"] is not None else -1.0
    # 1. center the x-only optimum at a = 0
    for _ in range(3):
        a_star, _v = best_xonly(vb, Hbar)
        P["sh"] += a_star
    a_star, PiStar = best_xonly(vb, Hbar)
    _, (v1, vM) = xonly_at(0.0, vb, Hbar)
    s0, s1, sM = uinv(vb), uinv(v1), uinv(vM)
    print(f"sh={P['sh']:.4f} a*={a_star:.2e} Pi*={PiStar:.6f} wages s0={s0:.4f} s1={s1:.4f} sM={sM:.4f}")
    # wall binding: moving v0 below vbar (re-optimizing a') must lose
    d = 1e-3
    _, Pi_d = best_xonly(vb - d, Hbar)
    print(f"wall slope (x-only) = {(PiStar - Pi_d) / d:.4f}  (>0: the wall binds)")

    # 2. knife: d Pi_y / d v00 = 0 at (0, vbar, vbar) with a' re-optimized (envelope: a' fixed ok)
    def slope_v00(beta):
        P["beta"] = beta
        h = 1e-6
        return (y_at(0.0, vb + h, vb, Hbar) - y_at(0.0, vb - h, vb, Hbar)) / (2 * h)

    grid = np.linspace(-8, 8, 161)
    vals = [slope_v00(b) for b in grid]
    roots = [brentq(slope_v00, grid[i], grid[i + 1]) for i in range(len(grid) - 1)
             if np.isfinite(vals[i]) and np.isfinite(vals[i + 1]) and vals[i] * vals[i + 1] < 0]
    print("knife roots beta:", ["%.4f" % r for r in roots])
    good = None
    for bt in roots:
        P["beta"] = bt
        h = 1e-4
        F = lambda a, v: y_at(a, v, vb, Hbar)
        f0 = F(0, vb)
        Faa = (F(h, vb) - 2 * f0 + F(-h, vb)) / h / h
        Fvv = (F(0, vb + h) - 2 * f0 + F(0, vb - h)) / h / h
        Fav = (F(h, vb + h) - F(h, vb - h) - F(-h, vb + h) + F(-h, vb - h)) / (4 * h * h)
        Fa = (F(h, vb) - F(-h, vb)) / (2 * h)
        lam_max = max(np.linalg.eigvalsh(np.array([[Faa, Fav], [Fav, Fvv]])))
        # gain from lowering v01 below the wall (must be < 0: the wall binds in the y world)
        g01 = (y_at(0.0, vb, vb - 1e-4, Hbar) - f0) / 1e-4
        f = fns(0.0)
        l00, l01 = f["dq"] / f["q"], f["dp"] / f["p"]
        print(f"  beta={bt:.4f}: l00={l00:.3f} l01={l01:.3f} dPi/da'={Fa:.2e} "
              f"Hess max eig={lam_max:.4f} gain from lowering v01={g01:.4f}")
        # beta > 0: r decreasing, the wall cell (0,1) has the larger likelihood ratio
        if lam_max < 0 and g01 < 0 and bt > 0:
            good = bt
    if good is None:
        print("no admissible knife")
        return
    P["beta"] = good
    print(f"using beta={good:.4f}")
    if P["noy"] >= 2:
        return
    run_global(s0, s1, sM, Hbar, PiStar)


# ---------------- steps 3-4 ----------------
T = np.linspace(0, 30, 6001)
DT = T[1] - T[0]


def chi(t):
    z = np.clip((t - P["t0"]) / (P["t1"] - P["t0"]), 0, 1)
    return z * z * z * (10 - 15 * z + 6 * z * z)


def tables():
    """action grid Bs (edges -8 and 30 stand for 'no best response'), probabilities, H(w, b) rows."""
    w0 = uinv(P["vbar"])
    Bneg = np.linspace(-8, -0.0025, 400)
    B = np.concatenate([Bneg, T])
    sel = np.concatenate([np.arange(len(Bneg)), len(Bneg) + np.where(T <= 4)[0][::2],
                          len(Bneg) + np.where(T > 4)[0][::10]])

    def Phi_tab(ws):
        ws = np.asarray(ws, float)[:, None]
        z = (ws - w0) * np.exp(P["lam"] * T)[None, :]
        integ = P["g"] * chi(T)[None, :] * np.exp(T)[None, :] * np.logaddexp(0.0, -z)
        cum = np.concatenate([np.zeros((ws.shape[0], 1)),
                              np.cumsum(0.5 * (integ[:, 1:] + integ[:, :-1]) * DT, axis=1)], axis=1)
        return np.concatenate([np.zeros((ws.shape[0], len(Bneg))), cum], axis=1)[:, sel]

    Bs = B[sel]
    Vb = V(Bs)

    def H_tab(ws):
        ws = np.asarray(ws, float)
        return u(ws)[:, None] - Vb[None, :] - Phi_tab(ws)

    return w0, Bs, fns(Bs), H_tab


def y_val(a, v00, v01, Hbar):
    """vectorized y_at: first-order family (valid for a' < t0, where Phi vanishes)."""
    f = fns(a)
    r0_ = Hbar + V(a) - f["q"] * v00 - f["p"] * v01
    r1_ = dV(a) - f["dq"] * v00 - f["dp"] * v01
    det = f["P1"] * f["dPM"] - f["PM"] * f["dP1"]
    v1 = (r0_ * f["dPM"] - f["PM"] * r1_) / det
    vM = (f["P1"] * r1_ - f["dP1"] * r0_) / det
    ok = (v1 < 0) & (vM < 0) & (v00 < 0) & (v01 < 0)
    lg = lambda v: -np.log(-np.where(ok, v, -1.0))
    x0, x1, xM = outputs()
    val = (f["P1"] * x1 + f["PM"] * xM
           - (f["q"] * lg(v00) + f["p"] * lg(v01) + f["P1"] * lg(v1) + f["PM"] * lg(vM)))
    return np.where(ok, val, -np.inf), v1, vM


def continuous(Hbar, PiStar):
    """dense first-order family in (a', v00, v01), a' in [-1, 0.95]; every point that beats Pi* is
    checked against the global incentive constraint on the action grid (far option included)."""
    w0, Bs, f, H_tab = tables()
    vb = P["vbar"]
    a_g = np.round(np.arange(-1.0, 0.951, 0.01), 10)
    v_g = np.unique(np.concatenate([np.linspace(vb - 1.5, -0.05, 146), [vb]]))
    A3, V00, V01 = np.meshgrid(a_g, v_g, v_g, indexing="ij")
    val, v1, vM = y_val(A3, V00, V01, Hbar)
    wall = V01 <= vb + 1e-12
    for name, mask in (("below or at the wall (v01 <= vbar)", wall),
                       ("above the wall (v01 > vbar)", ~wall)):
        vv = np.where(mask, val, -np.inf)
        idx = np.argsort(vv, axis=None)[::-1]
        print(f"{name}: relaxed max {vv.flat[idx[0]]:.6f} at a'={A3.flat[idx[0]]:.2f} "
              f"v00={V00.flat[idx[0]]:.3f} v01={V01.flat[idx[0]]:.3f} (Pi*={PiStar:.6f})")
        n_better = int(np.sum(vv > PiStar + 1e-7))
        best_feasible, n_checked = None, 0
        for k in idx[: min(n_better, 4000)]:
            ws = uinv(np.array([V00.flat[k], V01.flat[k], v1.flat[k], vM.flat[k]]))
            Hw = H_tab(ws)
            EU = f["q"] * Hw[0] + f["p"] * Hw[1] + f["P1"] * Hw[2] + f["PM"] * Hw[3]
            i = np.argmax(EU)
            n_checked += 1
            if EU[i] <= Hbar + 1e-9 and 0 < i < len(Bs) - 1:
                best_feasible = (vv.flat[k], A3.flat[k], ws)
                break
        print(f"   points above Pi*: {n_better}; checked {n_checked}; "
              + ("first globally IC one: Pi=%.6f a'=%.2f wages=%s" % (
                  best_feasible[0], best_feasible[1], np.round(best_feasible[2], 4))
                 if best_feasible else "none is globally incentive compatible"))


def Phi_inf(w):
    """Phi(w, +inf) for w > w0 (finite); +inf for w <= w0."""
    w0 = uinv(P["vbar"])
    if w <= w0:
        return np.inf
    integ = P["g"] * chi(T) * np.exp(T) * np.logaddexp(0.0, -(w - w0) * np.exp(P["lam"] * T))
    return float(np.sum(0.5 * (integ[1:] + integ[:-1])) * DT)


def convex_regions(Hbar, PiStar, verbose=True):
    """For each a' in [-1, 0.95] (where Phi and Phi_b vanish, so the first-order condition is linear in
    utilities) solve the convex program in u = (u00, u01, u1, uM):
        min  q(-ln -u00) + p(-ln -u01) + P1(-ln -u1) + PM(-ln -uM)
        s.t. EU(a') >= Hbar, local IC (first order), and the region constraint:
          W_x: u00 = u01 <= vbar      R_x: u00 = u01, L <= EU(a')
          W_y: u01 <= vbar            R_y: L <= EU(a')
    where L = (1 - theta) u1 + theta uM - V_inf is the limit of EU_sigma(b) as b -> inf when
    sigma(0,1) > w0 (Phi(s1), Phi(sM) at infinity are dropped here; the dense check keeps them).
    Returns the best value of each region over a'."""
    from scipy.optimize import minimize
    vb, th = P["vbar"], P["theta"]
    Vinf = P["A"] * P["tau"] * math.pi
    x0, x1, xM = outputs()
    res = {}
    for reg in ("W_x", "R_x", "W_y", "R_y"):
        best = (-np.inf, None)
        for a in np.arange(-1.0, 0.951, 0.025):
            f = {k: float(v) for k, v in fns(np.array(a)).items()}
            pr = np.array([f["q"], f["p"], f["P1"], f["PM"]])
            dpr = np.array([f["dq"], f["dp"], f["dP1"], f["dPM"]])
            Va, dVa = float(V(a)), float(dV(a))
            cons = [dict(type="ineq", fun=lambda u: pr @ u - Va - Hbar),
                    dict(type="eq", fun=lambda u: dpr @ u - dVa)]
            if reg.endswith("x"):
                cons.append(dict(type="eq", fun=lambda u: u[0] - u[1]))
            if reg.startswith("W"):
                cons.append(dict(type="ineq", fun=lambda u: vb - u[1]))
            else:
                cons.append(dict(type="ineq",
                                 fun=lambda u: (pr @ u - Va) - ((1 - th) * u[2] + th * u[3] - Vinf)))
            out = output_at = pr[2] * x1 + pr[3] * xM
            cost = lambda u: float(pr @ (-np.log(-u)))
            starts = [np.array([vb, vb, -0.5, -0.4]), np.array([vb - 0.5, vb + 0.3, -0.6, -0.5]),
                      np.array([vb - 0.3, vb - 0.1, -0.4, -0.3])]
            for u_init in starts:
                sol = minimize(cost, u_init, method="SLSQP", constraints=cons,
                               bounds=[(-50, -1e-6)] * 4, options=dict(maxiter=500, ftol=1e-12))
                if not sol.success:
                    continue
                viol = max([0.0] + [-c_["fun"](sol.x) for c_ in cons if c_["type"] == "ineq"]
                           + [abs(c_["fun"](sol.x)) for c_ in cons if c_["type"] == "eq"])
                if viol > 1e-7:
                    continue
                val = out - sol.fun
                if val > best[0]:
                    best = (val, (a, -np.log(-sol.x)))
        res[reg] = best
        if verbose and best[1] is not None:
            print(f"  {reg}: best {best[0]:.6f} (excess {best[0] - PiStar:+.2e}) at a'={best[1][0]:.3f} "
                  f"wages={np.round(best[1][1], 4)}")
        elif verbose:
            print(f"  {reg}: infeasible on the a' grid")
    return res


def run_global(s0, s1, sM, Hbar, PiStar):
    w0, Bs, f, H_tab = tables()
    x0, x1, xM = outputs()
    i0 = np.argmin(np.abs(Bs))
    Hs = H_tab([s0, s1, sM])
    EU = f["P0"] * Hs[0] + f["P1"] * Hs[1] + f["PM"] * Hs[2]
    far = np.abs(Bs) >= 0.3
    print(f"EU_s(0)={EU[i0]:.5f} (Hbar={Hbar}) argmax b={Bs[np.argmax(EU)]:.4f} "
          f"slack(|b|>=0.3)={EU[i0] - EU[far].max():.5f} EU_s(b=30)={EU[-1]:.5f}")
    # far option if the cell (0,1) pays slightly above the cliff
    Hup = H_tab([w0 + 1e-6])[0]
    EU_up = f["q"] * Hs[0] + f["p"] * Hup + f["P1"] * Hs[1] + f["PM"] * Hs[2]
    print(f"wall: sup far EU with s01 = w0 + 1e-6: {EU_up[far].max():.5f} vs EU_s(0)={EU[i0]:.5f} "
          f"(margin {EU_up[far].max() - EU[i0]:+.5f}, must be > 0); "
          f"limit margin at b=30: {EU_up[-1] - EU[i0]:+.5f}")
    P["_margin"] = EU_up[-1] - EU[i0]
    P["_slack"] = EU[i0] - EU[far].max()
    if P.get("conv"):
        print(f"convex regions (Pi*={PiStar:.6f}, V_inf - V(0) = {P['A'] * P['tau'] * math.pi - V(0.0):.4f}):")
        convex_regions(Hbar, PiStar)
        return
    if P.get("cont"):
        continuous(Hbar, PiStar)
        return

    def best_resp(EUm):
        i = np.argmax(EUm, axis=1)
        m = EUm[np.arange(EUm.shape[0]), i].copy()
        m[(i == 0) | (i == EUm.shape[1] - 1)] = -np.inf
        return i, m

    n = int(P["ngrid"])
    wg = np.unique(np.concatenate([np.linspace(-0.8, max(sM, s1) + 1.0, n), [s0, s1, sM]]))
    Hw = H_tab(wg)
    # x-only brute force
    best = (-1e9, None)
    for i in range(len(wg)):
        for j in range(len(wg)):
            EUm = (f["P0"] * Hw[i] + f["P1"] * Hw[j])[None, :] + f["PM"][None, :] * Hw
            k, m = best_resp(EUm)
            val = (f["P1"][k] * x1 + f["PM"][k] * xM
                   - (f["P0"][k] * wg[i] + f["P1"][k] * wg[j] + f["PM"][k] * wg))
            val = np.where(m >= Hbar - 1e-9, val, -1e9)
            l = np.argmax(val)
            if val[l] > best[0]:
                best = (val[l], (wg[i], wg[j], wg[l], Bs[k[l]]))
    print(f"x-only brute force: best={best[0]:.6f} at (s0,s1,sM,a')="
          f"{tuple(round(float(x), 4) for x in best[1])}; excess over Pi* = {best[0] - PiStar:+.2e}")
    if P["noy"]:
        return
    bestY = (-1e9, None)
    for i in range(len(wg)):
        for i2 in range(len(wg)):
            base = f["q"] * Hw[i] + f["p"] * Hw[i2]
            for j in range(len(wg)):
                EUm = (base + f["P1"] * Hw[j])[None, :] + f["PM"][None, :] * Hw
                k, m = best_resp(EUm)
                val = (f["P1"][k] * x1 + f["PM"][k] * xM
                       - (f["q"][k] * wg[i] + f["p"][k] * wg[i2] + f["P1"][k] * wg[j]
                          + f["PM"][k] * wg))
                val = np.where(m >= Hbar - 1e-9, val, -1e9)
                l = np.argmax(val)
                if val[l] > bestY[0]:
                    bestY = (val[l], (wg[i], wg[i2], wg[j], wg[l], Bs[k[l]]))
    print(f"y brute force: best={bestY[0]:.6f} at (s00,s01,s1,sM,a')="
          f"{tuple(round(float(x), 4) for x in bestY[1])}; excess over Pi* = {bestY[0] - PiStar:+.2e}")


if __name__ == "__main__":
    main()
