# Test whether iterating the simple product formula continues beyond two steps.
TestChain:=function(k)
local F,x,y,z,G,phi,P,w,d,i;
F:=FreeGroup("x","y","z");x:=F.1;y:=F.2;z:=F.3;
G:=F/[x*y^k/z,y*z^k/x,z*x^k/y];
phi:=IsomorphismPermGroup(G);P:=Image(phi);
x:=Image(phi,G.1);y:=Image(phi,G.2);z:=Image(phi,G.3);
w:=x*y/x/y;d:=w;
for i in [0..15] do
 Print(k," ",i," ",Order(d)," ",d=w^(z^i)," ",Filtered([0..3*k^2+1],j->d=w^(x^j)),"\n");
 d:=Product(List([0..k-1],j->x^j*d/x^j));
od;
end;;
TestChain(2);TestChain(3);QUIT;
