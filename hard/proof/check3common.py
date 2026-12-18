"""Exact polynomial checks for projective3.md and projective3class2.md.

Run with Python 3 and SymPy. Only elementary matrix and polynomial arithmetic.
"""
from sympy import Matrix, symbols, expand, Poly, eye, diag, zeros, rem


def diagonal():
    B = symbols("b0:3")
    D = diag(*B)
    M = Matrix(3, 3, symbols("m0:9"))
    N = D**2 * M * D
    C = M*N - N*M
    v = symbols("v")
    P = B[0]*B[1]*B[2]
    def c(i, j):
        return B[i]*B[j]*(B[j]-B[i])
    def term(i, j):
        return c(i,j)*M[i,j]*M[j,i]
    for step in (1,-1):
        A = zeros(3)
        for i in range(3):
            j, k = (i+step)%3, (i-step)%3
            assert expand(C[i,i]-term(i,j)+term(k,i)) == 0
            x, y, z = B[i], B[j], B[k]
            A[i,i], A[i,j] = x*x, y*(x+y)
            L = x*x*M[i,i] + y*(x+y)*M[j,j] + P*(y*z-x*x)*v
            entry = expand(C[i,j]).subs(M[i,k]*M[k,j], M[i,j]*c(i,j)*v)
            assert expand(entry - (y-x)*M[i,j]*L) == 0
            assert expand(L.subs({M[i,i]:c(j,k)*v, M[j,j]:c(k,i)*v})) == 0
        x, y, z = B
        assert expand(A.det() - P*(x+y+z)*(x*y+x*z+y*z)) == 0
    print("Diagonal case, both cyclic orders verified")


def jordan():
    a,b,c,d,e,f,g,h,j = symbols("a b c d e f g h j")
    M = Matrix([[a,b,c],[d,e,f],[g,h,j]])
    x = symbols("x")
    for p in (2, 3):
        D = Matrix([[1,1,0],[0,1,0],[0,0,x if p==2 else -1]])
        N = D**2 * M * D
        C = M*N - N*M
        def compare(i, j, expected, substitutions=None):
            z = (C[i-1,j-1]-expected).subs(substitutions or {})
            if p == 2:
                z = rem(expand(z), x*x+x+1, x)
            assert Poly(z, x, *M, modulus=p).is_zero, (i,j,z)
        compare(2,1,d*d-f*g)
        if p == 2:
            compare(1,1,a*d,{c:0})
            compare(1,2,a*a+a*e+b*d,{c:0})
        else:
            compare(2,3,e*f,{c:0})
            compare(3,1,(d-j)*g,{c:0})
            compare(3,3,f*h,{c:0})
            compare(1,1,-a*d+d*d-f*g,{c:0,e:0,h:0,j:d})
            compare(1,3,b*f,{c:0,e:0,h:0,j:d,a:0})
    print("Jordan cases in characteristics 2 and 3 verified")


def common_commutator():
    m = Matrix(3,3,symbols("x0:9"))
    R, C, B = m[:1,1:], m[1:,:1], m[1:,1:]
    adj = m.adjugate()
    assert expand(adj[1,1]+adj[2,2]-m[0,0]*B.trace()+(R*C)[0]) == 0
    a, b, c, d, e, f = symbols("a b c d e f")
    X, Y = Matrix([[a,b],[c,-a]]), Matrix([[d,e],[f,-d]])
    assert (X*Y + Y*X - (X*Y).trace()*eye(2)).applyfunc(expand) == zeros(2)
    h,s,t = symbols("h s t")
    u,v,w = Matrix([1,0]), Matrix([0,1]), Matrix([s,t])
    p,q,r = Matrix([[0,h]]), Matrix([[h,0]]), Matrix([[h*t,h*s]])
    assert (u*r+w*p)[0,1] == 2*h*s
    assert (v*r+w*q)[1,0] == 2*h*t
    print("Common commutator block calculations verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    diagonal()
    jordan()
    common_commutator()
