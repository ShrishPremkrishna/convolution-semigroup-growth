"""Check the paper: references, the claim index, the names in it, and some numbers. Python 3.10 or later, no other packages."""
from fractions import Fraction as Q
from math import cos, exp, factorial, pi, sqrt
from pathlib import Path
import random
import re

root = Path(__file__).resolve().parent
assert __debug__, "Run with assertions enabled"
tex = (root/"paper/growth.tex").read_text()


def structure():
    for ref, target in (("(?:eq)?ref", "label"), ("cite", "bibitem")):
        refs = {x.strip() for y in re.findall(r"\\"+ref+r"(?:\[[^\]]*\])?\{([^{}]*)\}", tex) for x in y.split(",")}
        tags = re.findall(r"\\"+target+r"\{([^{}]*)\}", tex)
        assert refs <= set(tags), refs-set(tags)
        assert len(tags) == len(set(tags))
        if ref == "cite":
            assert refs == set(tags), set(tags)-refs
    print("All references and citations have a target, and every source is cited.")


def names():
    """Look up the names of the claim index in the modules that its rows give, and those of the paper anywhere in lean/Walk."""
    declared = lambda name, text: re.search(r"(?:theorem|lemma|def|structure)\s+(?:[\w.]+\.)?"+re.escape(name)+r"(?![\w.])", text)
    count, index = 0, set()
    for line in (root/"claims.md").read_text().splitlines():
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) != 6 or not cells[3].strip() or cells[3].strip() == "File" or set(cells[2].strip()) <= set("-"):
            continue
        files = [x.strip() for x in cells[3].split(",")]
        text = {f: (root/"lean"/(f if f == "Challenge" else "Walk/"+f)).with_suffix(".lean").read_text() for f in files}
        for name in re.findall(r"`([\w.]+)`", cells[2]):
            assert any(declared(name, t) for t in text.values()), (name, files)
            if "Challenge" in files:
                assert declared(name, text["Challenge"]), (name, "Challenge")
            count += 1
            index.add(name)
    every = "\n".join(p.read_text() for p in (root/"lean/Walk").glob("*.lean"))
    body = tex[tex.index(r"\begin{tabular}"):tex.index(r"\end{tabular}")]
    paper = {x for x in re.findall(r"\\code\{([^{}]*)\}", body) if x != "Walk"}
    for name in paper:
        assert declared(name, every), name
    assert paper <= index, paper-index
    challenge = set(re.findall(r"^theorem (\w+)", (root/"lean/Challenge.lean").read_text(), re.M))
    assert len(challenge) == 14 and challenge <= index
    print(count, "names of the claim index and", len(paper), "names of the paper found in the Lean files.")


def bessel(k, x):
    return sum((x/2)**(2*m+k)/factorial(m)/factorial(m+k) for m in range(80))


def mean(rates, t, n=400):
    """E|Y_t| for jumps of size j at rate rates[j]: (1/pi) times the integral of (1-exp(-t psi))/(1-cos s) over [0, pi]."""
    total = 0.
    for i in range(n):
        s = (i+.5)*pi/n
        total += (1-exp(-t*sum(r*(1-cos(j*s)) for j, r in rates.items())))/(1-cos(s))
    return total/n


def numbers():
    for t in (.05, .3, 1, 2.5, 7):  # Section 1, one jump size at rate 1: E|Y_t|/sqrt(t)
        assert abs(mean({1: 1.}, t)/sqrt(t)-sqrt(t)*exp(-t)*(bessel(0, t)+bessel(1, t))) < 1e-12
    poisson = [exp(-1.5)*1.5**n/factorial(n) for n in range(60)]  # the same at t = 3 from two Poisson variables of mean 3/2
    direct = sum(a*b*abs(i-j) for i, a in enumerate(poisson) for j, b in enumerate(poisson))
    assert abs(direct-mean({1: 1.}, 3)) < 1e-12 and abs(direct-1.3195) < 1e-4
    assert abs(min(2*sqrt(n*(n+1))/(2*n+1) for n in range(1, 1000))-2*sqrt(2)/3) < 1e-12  # (1.2)
    assert abs(sqrt(2)*exp(-.5)-.8577) < 1e-4 and abs(2/exp(1)-.7357) < 1e-4  # Example 1.5
    for t in (.1, .5, 1):
        assert abs(sum(exp(-t)*t**n/factorial(n)*abs(n-t) for n in range(60))-2*t*exp(-t)) < 1e-12
    rng = random.Random(1)
    for _ in range(40):  # Theorem 1.2 for p = 1
        rates = {rng.randint(1, 9): 10**rng.uniform(-2, .3) for _ in range(3)}
        k = 10**rng.uniform(-1.5, .7)
        l = k*rng.uniform(1.2, 3)
        a, b = mean(rates, k), mean(rates, l)
        assert sqrt(l/k)*a < b < l/k*a, (rates, k, l)
        assert all(mean(rates, n*n*k) >= n*a for n in (2, 3))  # (1.1) for p = 1

    def product(*factors):
        out = [Q(1)]
        for f in factors:
            new = [Q(0)]*(len(out)+len(f)-1)
            for i, u in enumerate(out):
                for j, v in enumerate(f):
                    new[i+j] += u*v
            out = new
        return out
    square = [Q(-11, 10), Q(1)]  # Lemma 3.2(i), the identity for f, lowest degree first
    f = product([Q(16)], square, square, [Q(63, 100), Q(11, 5), Q(1)])
    f[0] -= Q(123, 625)
    f[1] += Q(198, 125)
    assert f == [12, 22, -48, 0, 16]
    assert Q(198, 125)/8 > Q(123, 625) and 12-Q(48, 64) > 0
    assert Q(121, 448) < Q(3, 10) and -Q(1, 2)+Q(3, 10)+Q(1, 8) < 0  # Lemma 3.2(ii)
    kernel = lambda y: (1-2*y*y)*exp(-y*y)
    c = lambda x, y: -y*exp(-y*y)/x+kernel(y)/2+x/8*(11-6*y+4*y**3)*exp(-y*y)
    for i in range(1, 80):
        for j in range(1, 80):
            x, y = i/20, j/20
            assert kernel(y) < c(x, y)-c(x, y+x)
            assert not (x <= y and 2*y*y <= 1) or c(x, y) < 0
    print("Numbers and identities in Sections 1 and 3 agree.")


structure()
names()
numbers()
