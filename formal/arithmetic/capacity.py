"""Integer bounds for the clock schedules and row supports."""
from dataclasses import dataclass

# Order of the sectors in DWordCap.sectors. All ordinary branches go both ways.
SECTORS = (2**40, 2**40, 2**34, 2**34, 2**24, 2**40)
B = sum(SECTORS)
PHASE, STANDARD, DIRECT, TERMINAL = 3, 126, 137, 121
HOPS, R = 34, 415
LOW = (157, 193, 301, 650, 1622, 4 * 3**7)


def s(a):
    return 2 * 3**a


def cover(x):
    """Least t with x <= 2^t, including equality."""
    assert x > 1
    t = (x - 1).bit_length()
    assert 2**(t - 1) < x <= 2**t
    return t


@dataclass(frozen=True)
class Plan:
    branch: str
    w: int
    inner: int
    support: int

    @property
    def reserve(self):
        return self.w + self.inner

    @property
    def degree(self):
        return PHASE + self.w + self.support


def root(p):
    # Root.lower and Root.upper select exactly one a as s(a+1) = 3*s(a).
    assert 20 <= p <= 510
    a, = [i for i in range(6, 10) if 32*p <= s(i) < 96*p]
    scan = 10 + (7*p + 3)//4
    t, T = cover(scan), cover(s(a))
    assert s(a-1) < 32*p <= s(a)
    assert 2*a + 5 <= p and t <= T <= min(2*a+1, t+6)
    return a, s(a), t, T


def stage(S, query, counts):
    # Sum the charges separately, including head and final increment.
    head = 1 + 2**37 * S**7
    gate = 2**19 * S**3
    inc = 2**7 * S**4
    commands = tuple(n * (query + gate + query + gate) for n in counts)
    fee = head + sum(commands) + inc
    assert fee == head + 2*sum(counts)*(query+gate) + inc
    return head, gate, sum(commands), inc, fee


def table(j, p):
    assert 0 < j and 2*j+5 <= p and s(j)+23+1 <= p
    q = 2**20 * s(j)**2
    fee = stage(s(j), q, (842939,))[-1]
    exponent = 44 + 7*(2*j+1)
    assert fee <= 2**exponent <= 2**TERMINAL and TERMINAL < s(j)
    return fee


def schedule(p):
    """Choose all clocks without reading m, r or any input bits."""
    if p < 7:
        return Plan("grouped", 75 if p <= 4 else 100, 0, 41)
    if p < 20:
        return Plan("trees", STANDARD, 0, 24)
    a, S, t, T = root(p)
    if p < 186:
        assert DIRECT < S
        return Plan("A", DIRECT, S, 24)
    if p < 510:
        assert a > 4 and 158 <= s(4) == 162 < S
        table(4, p)
        return Plan("table4", TERMINAL, S+s(4), 21)
    # A single witness for the left edge of the unbounded range.
    assert p == 510 and 5 < a and 3*s(5) <= S
    assert TERMINAL + s(5) < 2*s(5)
    table(5, p)
    return Plan("long510", TERMINAL, S+s(5), 21)


def interval(p, plan):
    """Return inclusive endpoints and assert that both r values reconstruct n."""
    M = 3**p
    u = plan.reserve
    lo, end = LOW[p-2:p] if p < 7 else (4*M, 12*M)
    if p >= 7:
        assert u + 64 <= 2*M
        assert 10*M < 16*(2*M//3 - 64)
    if p >= 20:
        assert u < 192*p <= M
    first, last = lo+PHASE, end+PHASE-1
    offset = u + 2*M + 64
    r0, r1 = lo-offset, end-1-offset
    assert 0 <= r0 <= r1 < 10*M
    for n, r in ((first, r0), (last, r1)):
        assert n == PHASE + u + (2*M+64+r)
    if p >= 7:
        assert (r0, r1) == (2*M-u-64, 10*M-u-65)
        assert r1-r0+1 == 8*M
    else:
        assert r0 == 0 and 64+r1 <= 16*M
        for m in range(lo, end):
            r = m-offset
            assert 0 <= r < 10*M and 64+r <= 16*M
            assert m == plan.w + (2*M+64+r)
    return first, last, r0, r1


def grouped(p, w):
    P, H = (4, 11) if p <= 4 else (7, 15)
    assert 1 <= p <= P
    M = 3**P
    U = 2**(2*H+2*P+25)
    A = (M+(12*M+64))*2**(2*H)+1
    length = 1+M*U+M*(2**(2*P)*U)+A*2**(2*P+21)+M*U
    assert 2*(12*M+64) < 2**(H+1)
    assert max(A+3, length) <= 2**w
    return P, H, A+3, length


def tree_profile(p, r):
    M = 3**p
    N, K = M-1, 64+r
    # Column lengths are M,M,r. Root 0 has only the non-loop child 1.
    assert max(M, r) <= 2**HOPS
    for length in (M, r):
        if length:
            j = length - 1
            for _ in range(HOPS):
                j //= 2
            assert j == 0
    assert R == 3*2*(HOPS+1+HOPS)+1
    rest = K + N+N + 1
    C = (N+rest) * (4*(rest+1)**2)
    assert C == 4*(3*M+r+62)*(2*M+r+64)**2
    half = 2496 * (6*(4*(K+N+1)**2))
    pair = half + half
    assert pair == 119808*(K+M)**2
    unit = N * (pair*R)
    after, leaves, before = 3*unit, C*(2496*R), unit
    physical = 1 + after + leaves + before
    assert physical == 1 + (4*N*119808*(K+M)**2 + C*2496)*R
    assert max(C+3, physical) <= 2**STANDARD
    return C+3, pair, after, leaves, before, physical


def seed_layout(p, r, S, t):
    """D300Word.parts_length, packed, room. The seven initial blocks stay unchanged."""
    M = 3**p
    n0 = 2*M + 64 + r
    h = cover(n0)
    assert h <= 2*p+5 and h <= (7*p+3)//4+10 <= 2**t
    block = 2**(12*p)
    job = 2**(2*h+2*p+25)
    leaf = 2**(2*p+21)
    fan = (M-1)*job
    sizes = (1, fan, M*(2**(2*p)*job), (M-1)*4**h*leaf,
             (n0-2)*4**h*leaf, leaf, fan)
    assert max(sizes) <= block and 7*block < 2**S


def stage_profile(p, plan):
    a, S, t, T = root(p)
    g = max((5*t+1)//2, 2*t+6)
    H = 19 + g
    assert 5*t <= 2*g and 2*T <= 6+g
    assert B == 3*2**(6+22+12)+2*2**(22+12)+2**(12+12) == 3332911398912
    halves = 2*(4*4**H-2)
    if plan.branch == "A":
        assert a <= 8 and t <= 9 and T <= 14 and H <= 43
        query = 2 + 8*4**H*(2*T+1)
        assert 2 + halves*(T+1+T) <= query
        counts, capacity = SECTORS, DIRECT
    elif plan.branch == "table4":
        assert a <= 9 and t <= 10
        query = 224*(4*S+1)*4**H
        assert halves*28*(4*S+1) <= query
        counts, capacity = SECTORS, s(4)
    else:
        assert p == 510 and plan.branch == "long510"
        H, g = 19+4*t, ""
        query = 336*(4*S+1)*4**H
        counts, capacity = (2**54,), s(5)
    head, gate, branches, inc, fee = stage(S, query, counts)
    assert fee <= 2**capacity and capacity < S
    if plan.branch == "table4":
        assert fee <= 2**158
    if p == 510:
        assert cover(fee) <= 105+T+8*t <= 105+9*(2*a+1) <= capacity
    return (plan.branch, a, S, t, T, g, H, query, head, gate, branches,
            inc, fee, cover(fee), capacity, plan.reserve, plan.degree)
