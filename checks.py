"""Exact-rational certificates for the numerical results. Python 3.10+.
Run without -O. No data downloads or third-party packages are needed.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def silence(d, f, M=Q(1)):
    assert 0 < f < M and d >= 0
    return f / (M - d) if d < M - f else Q(1)


def phi(d, f, M=Q(1)):
    return d * (1 - silence(d, f, M)**2)


def step(state, f, R, delta, z=Q(1), M=Q(1)):
    L, W = state
    assert 0 < delta < 1 and R > M - f and 0 <= z <= 1
    d = z * delta * L
    a = silence(d, f, M)
    return (R + d*(1-a), 1 + z*(1-a*a)*W)


def path(n, f, R, delta, M=Q(1)):
    v = [(Q(0), Q(0))]
    for _ in range(n):
        v.append(step(v[-1], f, R, delta, M=M))
    return v


def peak_bracket(f, M=Q(1)):
    # Strictly decreasing cubic, signs at the two endpoints are opposite.
    lo, hi = Q(0), M-f
    def polynomial(p):
        return (M-p)**3 - f*f*(M+p)
    for _ in range(80):
        mid = (lo+hi)/2
        if polynomial(mid) >= 0:
            lo = mid
        else:
            hi = mid
    assert polynomial(lo) >= 0 > polynomial(hi)
    return lo, hi


def display(x):
    return f"{float(x):.8f}"


def paper_table():
    R, delta = Q('1.1'), Q('.5')
    print("f          W4         D5         W5(auto)   W5(.97)    z*         W5(opt)")
    for f in map(Q, ['.001', '.002', '.003', '.005', '.01', '.02']):
        v = path(5, f, R, delta)
        L, W = v[4]
        D = delta*L
        z = Q('.97')
        _, restored = step(v[4], f, R, delta, z)
        plo, phi_hi = peak_bracket(f)
        zl, zh = min(Q(1), plo/D), min(Q(1), phi_hi/D)
        # z rises, while private award probability falls. Bound separately.
        low = 1 + zl * (1 - silence(zh*D, f)**2) * W
        high = 1 + zh * (1 - silence(zl*D, f)**2) * W
        assert high-low < Q(1, 10**15)
        assert display(zl) == display(zh) and display(low) == display(high)
        assert high >= restored
        print(" ".join(map(display, [f, W, D, v[5][1], restored, zl, low])))
        if f == Q('.001'):
            assert W > Q('3.99') and D > 1-f and v[5][1] == 1
            assert v[4][1] == path(8, f, R, delta)[8][1]
            assert restored > Q('4.8')
            assert z*v[5][1] + 1-z == 1
            print("   At z=.97, double refusal probability", display(silence(z*D,f)**2))
            # With a public signal and fixed mean, check the tangency root.
            def tangent(x):
                deriv = 1-f*f*(1+x)/(1-x)**3
                return phi(x, f) + (D-x)*deriv
            l, h = phi_hi, 1-f
            for _ in range(80):
                x = (l+h)/2
                if tangent(x) >= 0:
                    l = x
                else:
                    h = x
            assert tangent(l) >= 0 > tangent(h)
            assert z*D < l < h < Q('.99')*D
            print("   Tangency as probability",display(l/D))
            # Exact lower certificate at prior .99 with a two-message signal.
            x = Q('.975')*D
            prob = Q('.01')*D/(D-x)
            assert prob*x+(1-prob)*D == Q('.99')*D
            print("   .99 pooling, two messages",display(1+phi(Q('.99')*D,f)*W/D),
                  display(1+prob*phi(x,f)*W/D))
            assert 1+prob*phi(x,f)*W/D > 2


def additional_checks():
    f, R, delta = Q('.05'), Q('1.05'), Q('.8')
    v = path(12, f, R, delta)
    assert v[2][1] == Q(487,256) and delta*v[2][0] == Q('1.302')
    assert all(v[t] == v[t+2] for t in range(1,11))
    # Strict case with the same positive cost and 3 consecutive active links.
    f, R, delta = Q('.05'), Q('1.05'), Q('.4')
    v = path(5, f, R, delta)
    D = [delta*L for L, W in v]
    a = [silence(d,f) for d in D]
    assert max(a) < 1
    d = [1-f/b for b in a]
    delta_fit = (d[2]-d[1])/(d[1]*(1-a[1]))
    assert delta_fit == delta and d[1]/delta_fit == R
    assert all(d[t+1] == d[1]+delta_fit*d[t]*(1-a[t]) for t in range(1,5))
    # The active-link abstention formula is an equilibrium condition.
    for b, u in zip(a, D):
        assert b == f + u*b
        for x in [b/2, b, (1+b)/2, Q(1)]:
            win = min(Q(1), b/x)
            assert x*win-f-u*b == min(Q(0), x-b)
    # Explicit witnesses for each of the first eight possible periods.
    for k in range(2,10):
        delta = Q(1,2)
        R = 1/(1-delta**k)+delta**k/8
        f = Q(1,10**(k+2))
        s = path(k+1,f,R,delta)
        assert s[k][1] > k-Q(1,100) and s[k+1] == (R,Q(1))
        assert step(s[k],f,R,delta,Q('0.999')/(delta*s[k][0]))[1] > k+1-Q('0.25')*k
    # Parameter family in the Lean proof, evaluated at its limiting point.
    for k in (2, 3, 4, 20, 200):
        x = Q(1,2)**k
        R = 1+Q(3,2)*x
        assert R*(1-2*x) < 1 < R*(1-x)
    print("Exact checks passed.")


def random_horizon():
    # The list continues with probability gamma. A stationary cost d solves
    # d = g*(R + d*(1-a(d))) with g = delta*gamma. The gap rises in d.
    f, R, delta, gamma = Q('.001'), Q('1.1'), Q('.5'), Q(1)
    g = delta*gamma
    assert g*R < 1-f
    def gap(d):
        return d - g*(R + d*(1-silence(d, f)))
    lo, hi = Q(0), 1-f
    assert gap(lo) < 0 < gap(hi)
    for _ in range(80):
        mid = (lo+hi)/2
        if gap(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert gap(lo) < 0 <= gap(hi)
    def served(d):
        return 1/(1-gamma*(1-silence(d, f)**2))
    assert display(lo) == display(hi) and display(served(lo)) == display(served(hi))
    assert Q('.109') < silence(lo, f) < Q('.111') and 82 < served(hi) < 83
    print("Random horizon, stationary d, refusal, service",
          display(lo), display(silence(lo, f)), display(served(lo)))


if __name__ == "__main__":
    paper_table()
    additional_checks()
    random_horizon()
