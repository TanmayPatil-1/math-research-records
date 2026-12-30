"""Independent direct check of the sharp forward-stability examples."""
def check(d):
    n=1<<d
    forward=[set() for _ in range(n)]
    receive=[set() for _ in range(n)]
    # Active i has coordinate 2i+1. Every even 2j with 1<=j<n is a
    # midpoint, and the extra hubs all come after the active list.
    total=[0,0]
    def add(i,h,out):
        assert h not in forward[i]|receive[i]
        (forward[i] if out else receive[i]).add(h)
        total[0 if (h>2*i+1)==out else 1]+=1
    def build(a,b):
        if b-a==1:return
        c=(a+b)//2
        for i in range(a,b):add(i,2*c,i<c)
        build(a,c);build(c,b)
        k=(c-a).bit_length()-1
        left=[];right=[]
        for t in range(1,k+1):
            size=(c-a)>>t
            left.append((range(a+size,a+2*size),2*(a+size)))
            right.append((range(b-2*size,b-size),2*(b-size)))
        for L,hL in left:
            add(b-1,hL,True)
            for R,hR in right:
                if len(L)<=len(R):
                    for x in L:add(x,hR,False)
                else:
                    for y in R:add(y,hL,True)
        for R,hR in right:add(a,hR,False)
        z=2*n+2*c
        add(b-1,z,True);add(a,z,False)
    build(0,n)
    for i,out in enumerate(forward):
        for j,inc in enumerate(receive):
            if i==j:continue
            assert any((h-2*i-1)%(4*n)<(2*j-2*i)%(4*n) for h in out&inc)
    assert total==[d*n+n-1,3*d*n//2-2*(n-1)]
    print(n,*total,sep=',')
if __name__=='__main__':
    print('n,increasing,decreasing')
    for d in range(1,11):check(d)

