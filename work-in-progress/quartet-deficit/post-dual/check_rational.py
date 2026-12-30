"""Verify the larger templates, including a rational certificate at t=131/200."""
from check_templates import read, check, align, expand, base, root
from fractions import Fraction as F

expected=[
    [[3,4,6,11],[6,8,8,8,11],[3,7,9,11,11],[13]],
    [[5,6,10,11,11],[4,8,9,10,10,10],[3,8,9],[6,10,11,11]],
    [[17],[3,8,13,15],[4,6,8,11,13],[5,8,8,8,10,13,13,13,15,17,19,19]],
]
def log_interval(z):
    """Exact positive-real log bounds for rational z>1."""
    a=(z-1)/(z+1)
    assert 0<a<1
    n=20
    lo=2*sum(a**(2*i+1)/(2*i+1) for i in range(n))
    hi=lo+2*a**(2*n+1)/((2*n+1)*(1-a*a))
    return lo,hi

def test():
    templates=dict(read('template-655.txt'))
    t=F(131,200)
    v=[F(1),F(83859,10**5),F(75676,10**5)]
    w=[100,81,68]
    mat=[]
    for i,f in templates.items():
        print('Template',i,'checked',len(check(f)),'ordered pairs')
        row=[[] for _ in range(4)]
        for j,d,_,_ in align(i,f):row[j].append(d)
        assert list(map(sorted,row))==expected[i]
        mat.append([{d:c.count(d) for d in c} for c in row])
        coeff=[sum(t**d for d in c) for c in row]
        difference=sum(a*b for a,b in zip(coeff,v+[1]))-v[i]
        assert difference>F(7,10**5)
        print('rational difference > 7/100000, actual ≈',float(difference))
        assert sum(a*b for a,b in zip(coeff,w))<F(99,100)*w[i]
    root(mat,654,655)
    # Check the stated decimal upper bound using rational log intervals.
    from check_templates import fixed
    q_hi=F(65498806958651504917,10**20)
    assert fixed(mat,q_hi)[0]>1
    upper=log_interval(F(2))[1]/log_interval(1/q_hi)[0]
    assert upper < F(163811039925,10**11)
    print('certified gamma < 1.63811039925')
    previous=[base()]*3
    for i in range(2):
        previous=[expand(j,f,previous) for j,f in templates.items()]
        print('Step',i+1,'checked full covers',list(len(f.rows) for f in previous))
if __name__=="__main__":test()

