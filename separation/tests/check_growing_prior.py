"""Exact finite checks for the growing prior and contour estimates.
These are exponent and algebra checks, not a proof of the asymptotic
bounds or of the transcript comparison. No external packages are used.
"""
import json
from fractions import Fraction as F


def main():
    valid = {}
    rejected = {}

    def check(group, inequality):
        assert inequality, group
        valid[group] = valid.get(group, 0) + 1

    def reject(name, inequality):
        assert not inequality, name
        rejected[name] = True

    # T=S/log S, R=X*T^(3/2) where X is a large positive constant.
    radius = F(3, 2)
    filter_power = F(20, 21)
    read_power = F(20, 3)
    check("scale", radius * read_power == 10)
    check("scale", F(3, 20) * read_power == 1)
    check("scale", 2 * radius == 3)
    check("scale", radius * filter_power == F(10, 7) > 1)
    check("scale", 2 * radius > F(5, 2) > 2)
    check("scale", 2 * radius - 2 >= 1)
    reject("old_filter", radius * F(1, 2) > 1)
    reject("multiplied_terminal", (radius - F(1, 2))*filter_power > 1)
    reject("old_read_power", radius * F(16) == 10)
    reject("oversized_damping_cutoff", 2*radius>3)
    check("prior", 2 * (1 + 20) / F(32) < 2)
    check("prior", F(1,10)+F(61,180)**2/2 < F(16,100))
    check("prior", F(25)/(2*F(3,2)**2)>5)
    check("prior", F(16,100) < F(17,100))
    check("prior", F(2,5)**2 > F(14,100)**2 * 2*F(22,7))
    # Values of the strong and weak affine targets.
    strong_gap = (8-5*F(8,6))/(2+F(8,6))
    check("value", strong_gap == F(2,5))
    check("value", F(1,4)*F(1,24)>F(1,100))
    check("value", F(4,4*10**9)*100**2 < F(1,9600))
    check("value", F(1,48*200)==F(1,9600))
    check("value", F(1,200*8*24)==F(1,38400))
    check("value", F(1,38400)-F(1,10**8)>F(1,10**6))
    check("value", F(2,3)-F(1,100)-F(1,100)>F(1,2))
    reject("old_multiset_size",F(4,4*10**7)*100**2<F(1,9600))
    # Validate power tracking uniformly along the scaling of M.
    for M in range(1,1001):
        check("residual", 2-30*M < -2*read_power*M)
        check("residual", 4*240*M + 2 <= 1000*M)
        check("residual", F(120*M+1,4) > 2*read_power*M + 2)
        check("residual", F(1000000*M,1000) > read_power*M)
        check("residual", F(20*4*M-2) * F(2,3) >= 13*4*M)
    # 2/3 < log(100/51) via log r >= 2*(w + w^3/3), w=(r-1)/(r+1).
    w = F(49,151)
    check("damping", 2*(w+w**3/3)> F(2,3))
    reject("shorter_neumann_truncation",2-100*F(1,8) < -2*read_power)
    print(json.dumps({"passed":valid,"rejected":rejected},sort_keys=True))


if __name__ == "__main__":
    main()
