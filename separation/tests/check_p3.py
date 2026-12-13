"""Finite algebra checks for the stopped-coordinate and cubic estimates."""
from itertools import product
from collections import Counter
import json

def mat(m,n,fn):
    return [[fn(i,j) for j in range(n)] for i in range(m)]
def product2(a,b):
    t=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in t] for row in a]
def plus(*terms):
    return [[sum(c*a[i][j] for c,a in terms) for j in range(len(row))]
            for i,row in enumerate(terms[0][1])]
def diff(a,b):
    return plus((1,a),(-1,b))
def p3(z,d):
    return plus((1,product2(product2(z,z),z)),(-1,product2(d,z)),
                (-1,product2(z,d)))
def cut(z,rows,cols):
    return [[z[i][j] for j in cols] for i in rows]

def cubic(c):
    # Every other entry is unread or has a realized sign.  The new
    # read can also be zero, while its conditional variance is one.
    edges=list(product(range(2),range(2,5)))
    for edge in edges:
        e=mat(5,5,lambda i,j:int((i,j)==edge or (j,i)==edge))
        f=product2(e,e)
        others=[p for p in edges if p!=edge]
        for seq in product((-2,0,2),repeat=5):
            z=mat(5,5,lambda i,j:0)
            d=mat(5,5,lambda i,j:0)
            for (i,j),x in zip(others,seq):
                if x:
                    z[i][j]=z[j][i]=x
                    d[i][i]+=1
                    d[j][j]+=1
            a=diff(product2(z,z),d)
            l=plus((1,product2(e,a)),(1,product2(a,e)),(1,product2(product2(z,e),z)))
            q=plus((1,product2(f,z)),(1,product2(z,f)))
            before=p3(z,d)
            updates=[]
            for x in (-2,0,2):
                zz=plus((1,z),(x,e))
                dd=plus((1,d),(1,f))
                val=p3(zz,dd)
                inc=diff(val,before)
                assert inc==plus((x,l),(x*x-1,q),(x*x*x-2*x,e))
                c['updates']+=1
                c['omit_centered_square']+=inc!=plus((x,l),(x*x*x-2*x,e))
                c['omit_cubic_term']+=inc!=plus((x,l),(x*x-1,q))
                updates.append(inc)
                H=(0,2);L=(1,3,4)
                h=cut(zz,H,H)
                b=cut(zz,H,L)
                bt=cut(zz,L,H)
                s=diff(product2(b,bt),cut(dd,H,H))
                t=product2(product2(b,cut(zz,L,L)),bt)
                assert cut(val,H,H)==plus((1,product2(product2(h,h),h)),
                      (1,product2(h,s)),(1,product2(s,h)),(1,t))
                c['block_identities']+=1
            # The law assigns probabilities 1/8, 3/4, 1/8 respectively.
            assert plus((1,updates[0]),(6,updates[1]),(1,updates[2]))==mat(5,5,lambda i,j:0)
            c['zero_drift']+=1

def prefixes(c):
    for n in range(1,8):
        for mass in product((1,4,25),repeat=n):
            total=sum(mass)
            def rec(lo,hi,k,bound):
                if lo==hi:
                    return []
                w=sum(mass[lo:hi])
                assert w*(1<<k)<=total
                i=lo
                while 2*sum(mass[lo:i+1])<w:
                    i+=1
                if bound<=i:
                    return rec(lo,i,k+1,bound)
                return [(k,0,range(lo,i)),(k,1,range(i,i+1))]+rec(i+1,hi,k+1,bound)
            for b in range(n+1):
                parts=rec(0,n,0,b)
                assert len(set((k,v) for k,v,_ in parts))==len(parts)
                assert [j for _,_,r in parts for j in r]==list(range(b))
                c['prefix_decompositions']+=1
            c['equal_count_split_fails']+=2*sum(mass[:n//2])>total

def main():
    out=Counter()
    cubic(out)
    prefixes(out)
    # An increment selected after seeing its sign is not centered.
    vals=[-2]+[0]*6+[2]
    assert sum(vals)==0 and sum(x*x for x in vals)==8
    assert sum(x for x in vals if x>0)==2
    out['future_sign_rejected']+=1
    assert all(out[k]>0 for k in ('equal_count_split_fails','omit_centered_square','omit_cubic_term'))
    print(json.dumps(dict(out),sort_keys=True))

if __name__=='__main__':
    main()
