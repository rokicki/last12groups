"""Check the class 2 substitutions by reduced words in C3*C3.

Use a=p, b=q, lowercase x=U and y=V. Capitalization means inversion.
No external dependencies.
"""

def inv(s):
    return s[::-1].swapcase()

def c33(w):
    z = []
    for c in w:
        assert c in 'aAbB'
        if z and z[-1].lower() == c.lower():
            if z.pop() == c:
                z.append(c.swapcase())
        else:
            z.append(c)
    return ''.join(z)

def substitute(w, x, y):
    d = {'x': x, 'X': inv(x), 'y': y, 'Y': inv(y)}
    return ''.join(d[c] for c in w)

def c2z(w):
    # U has order dividing two. V is free.
    z = []
    for c in w.replace('X', 'x'):
        if z and ((z[-1] == c == 'x') or z[-1] == inv(c)):
            z.pop()
        else:
            z.append(c)
    return ''.join(z)

def check():
    t = 'aba'
    p = ['a', 'b']
    for j in range(2, 5):
        p.append(c33(inv(p[-1]) + t + inv(p[-1])))
    u, v = 'bA', 'aba'
    def uv(w):
        return c33(substitute(w, u, v))
    assert c33('a' + u + 'A') == v
    assert c33('a' + v + 'A') == uv('YX')
    assert c33('a' + uv('YX') + 'A') == u
    d, e = 'yxYX', 'yxyxYYXX'
    assert uv(d) == c33('ab'*3)
    assert uv(e) == c33((p[1]+p[2])*3) == c33('abaB'*3)
    closure = p[4] + t + 'A' + inv(t)
    r = 'YYXXYxyxYYXXyxyXYYXXyX'
    assert c33('aa' + closure + 'AA') == uv(r)
    assert c2z(r) == c2z('YYY' + 'xyXY'*2 + 'x')
    assert c2z('xyXY') == c2z(inv(d))
    print('PASS cyclic action, both commutator words and shifted closing relation')
    print('With U^2=1 the closing relation is', c2z(r))

if __name__ == '__main__':
    check()
