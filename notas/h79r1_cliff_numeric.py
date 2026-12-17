"""Instância discreta do modelo do penhasco (nota, seção 12).

H(w, b) = -exp(-w) - (exp(b(1-w)) - 2)/b, A = (1, B_max], c = 0, principal neutro ao risco.
x em 10*{0,1,2,3}; f(x,b) proporcional a exp(BETA (1 - 1/b) x/10) (inclinação exponencial).
Sinal y em {0,1} informativo só em x = 0: q(y=1 | x=0, b) = 1 - 1/(2b).
Para cada B_max: valor do principal só com x (V_x) e com (x, y) (V_xy), e o contrato ótimo.
"""
import numpy as np
from scipy.optimize import minimize

X = 10.0 * np.array([0.0, 1.0, 2.0, 3.0])
L = np.array([0.4, 0.3, 0.2, 0.1])
Hh = np.array([0.0, 0.2, 0.3, 0.5])
HBAR = 0.3
D = 100.0


def H(w, b):
    return -np.exp(-w) - (np.exp(np.minimum(b * (1 - w), 700)) - 2) / b


BETA = 2.0
KX = 10.0


def fx(b):
    w = np.exp(BETA * (1 - 1 / b) * X / KX)
    return w / w.sum()


def fxy(b):
    """Cells: (x=0,y=0), (x=0,y=1), x=1, x=2, x=3."""
    f = fx(b)
    q = 1 - 1 / (2 * b)
    return np.array([f[0] * (1 - q), f[0] * q, f[1], f[2], f[3]])


XY = 10.0 * np.array([0.0, 0.0, 1.0, 2.0, 3.0])


def solve(a, grid, dens, xs, rng, starts=6):
    fa = dens(a)
    others = np.array([b for b in grid if b != a])
    FB = np.array([dens(b) for b in others])

    def g(s):
        ua = H(s, a) @ fa
        ub = np.einsum("ij,ij->i", H(s[None, :], others[:, None]), FB)
        return np.concatenate([[ua - HBAR], ua - ub])
    cons = [{"type": "ineq", "fun": g}]
    bounds = [(0.0, D + x) for x in xs]
    best = None
    for _ in range(starts):
        s0 = rng.uniform(0.2, 3.0, size=len(xs))
        r = minimize(lambda s: s @ fa, s0, method="SLSQP", bounds=bounds, constraints=cons,
                     options={"maxiter": 500, "ftol": 1e-12})
        if not r.success:
            continue
        viol = g(r.x).min()
        if viol < -1e-7:
            continue
        if best is None or r.fun < best.fun:
            best = r
    return best


def value(grid, dens, xs, rng):
    out = None
    for a in [b for b in grid if b <= 4.0]:
        r = solve(a, grid, dens, xs, rng)
        if r is None:
            continue
        v = xs @ dens(a) - r.fun
        if out is None or v > out[0]:
            out = (v, a, r.x)
    return out


def main():
    rng = np.random.default_rng(0)
    for bmax in [5, 10, 20, 40, 80]:
        grid = np.unique(np.concatenate([np.linspace(1.1, 4.0, 15),
                                         np.geomspace(4.0, bmax, 15)]))
        vx = value(grid, fx, X, rng)
        vxy = value(grid, fxy, XY, rng)
        print(f"B_max={bmax:>3}  V_x={vx[0]:.6f} (a={vx[1]:.3f}, s={np.round(vx[2], 4)})", flush=True)
        print(f"          V_xy={vxy[0]:.6f} (a={vxy[1]:.3f}, s={np.round(vxy[2], 4)})"
              f"  ganho={vxy[0] - vx[0]:.2e}", flush=True)


if __name__ == "__main__":
    main()
