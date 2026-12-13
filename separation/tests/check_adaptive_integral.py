"""Two-coordinate posterior diagnostic for Appendix H (standard Python 3.11).
No use of pre-existing paper tests. Numerical checks, not formal certificates.

The first target observation g=beta*y+noise selects one of two independent
damped row factors. The score r of the chosen row has mean w*x*y, where
w is selected by the sign of g. An anchor reading c has mean a*y. The
other row is never observed and integrates out, leaving a two-dimensional
posterior. Each realized path fixes its address at the time of conditioning.
"""
import cmath, json, math


def quadrature(degree):
    """Legendre roots and weights, then an integral over four positive strips."""
    out = []
    for j in range(1, degree+1):
        z = math.cos(math.pi * (j-0.25) / (degree+0.5))
        for _ in range(20):
            p,q = 1.0, z
            for k in range(2,degree+1):
                p,q = q, ((2*k-1)*z*q-(k-1)*p)/k
            derivative = degree*(p-z*q)/(1-z*z)
            update = q/derivative
            z -= update
            if abs(update)<1e-15: break
        weight = 2/((1-z*z)*derivative**2)
        for strip in range(4):
            out.append((2*strip+1+z, weight))
    return out


def case(g,r,c,step,degree):
    beta, t, a, width = .27,.19,.55,2.1
    w = .59 if g>0 else -.31
    d = w*w
    h = a*c
    left = 1+d
    center = -w*r
    right = 1+d+a*a
    determinant = left*right-center**2
    vx,vy = -center*g/determinant,left*g/determinant
    dx,dy = 0.,0.
    for n in range(step+1):
        determinant = (left+dx)*(right+dy)-center**2
        assert determinant>.01
        kxx,kxy,kyy = (right+dy)/determinant,-center/determinant,(left+dx)/determinant
        mx,my = kxy*h,kyy*h
        if n!=step:
            dx,dy = d*(kyy-1+my*my),d*(kxx-1+mx*mx)

    # P=diag(0,d/sqrt(lambda)), lambda is fixed by the recorded address.
    p = d/math.sqrt(1.2 if g>0 else .7)
    def logdens(x,y,z):
        return (-.5*(x*x+y*y) - (x/width)**4
                +w*r*x*y - .5*d*(x*y)**2 + h*y-.5*a*a*y*y
                +z*g*y - .5*(z*y)**2)
    pos = quadrature(degree)
    grid = [(-z,u) for z,u in pos]+pos
    # kappa=4. "cut" adds 1{x>0} before integration by parts.
    main=norm=cut=cutnorm=reverse=missing=mass=0.
    initial=shifted=0j
    for x,xw in grid:
        for y,yw in grid:
            density = logdens(x,y,beta)
            weight = xw*yw*math.exp(density)
            mass += weight
            Y = p*(y*y-kyy-my*my)
            rx = -x*(d*(y*y-1)-dx)-4*x**3/width**4
            ry = -y*(d*(x*x-1)-dy)+beta*g-beta**2*y
            ux,uy = kxy*p*(y+my),kyy*p*(y+my)
            residual = (rx*ux+ry*uy)*Y**3
            hessian = 6*p*y*uy*Y**2
            err = Y**4-residual-hessian
            common = abs(Y**4)+abs(residual)+abs(hessian)
            main += weight*err
            norm += weight*common
            if x>0:
                cut += weight*err
                cutnorm += weight*common
            reverse += weight*(err+2*(x*dx*ux+y*dy*uy)*Y**3)
            missing += weight*(err+(beta*g-beta**2*y)*uy*Y**3)
            # Both integral paths must include every latent point.
            z = complex(beta,t)
            initial += xw*yw*cmath.exp(logdens(x,y,z))
            shifted += xw*yw*cmath.exp(logdens(x+1j*t*vx,y+1j*t*vy,z))
    return (abs(main)/norm,abs(initial-shifted)/mass,
            abs(cut)/cutnorm,abs(reverse)/norm,abs(missing)/norm)


def main():
    records=[(-1.7,.8,1.6),(-.6,-1.3,-.3),(.9,.8,1.5),(1.4,-.5,-.8)]
    checks = {}
    for degree in (14,18):
        values = [case(*row,step,degree) for row in records for step in (1,2,4)]
        assert max(row[0] for row in values)<1e-10,values
        assert max(row[1] for row in values)<1e-10,values
        invalid = [sum(row[i]>1e-6 for row in values) for i in (2,3,4)]
        assert min(invalid)>=len(values)-1, invalid
        checks[degree] = {"L7":len(values),"contour":len(values),
            "reject_truncated_posterior":invalid[0],
            "reject_reversed_correction":invalid[1],
            "reject_omitted_target":invalid[2]}
    print(json.dumps(checks,sort_keys=True))


if __name__ == "__main__":
    main()
