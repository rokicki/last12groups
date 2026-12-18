LoadPackage("ace");;
CheckTri:=function(k,cap)
local F,a,b,t,p,r,i,E1,R,stats,L,g,h,w,base;
F:=FreeGroup("a","b");a:=F.1;b:=F.2;
t:=a*b*a;
p:=[a,b];
for i in [2..k] do
 Add(p, p[i]^-1*t/p[i]);
od;
r:=p[k+1]*t/a/t;
base:=[a^3,b^3,(a*b)^6,(a*b*a/b)^6];
if k=2 then base:=base{[1..2]};elif k=3 then base:=base{[1..3]};fi;
R:=Concatenation(base,[r]);
Print("k = ", k," ", R, "\n");
g:=F/R;
Print(AbelianInvariants(g)," ",AbelianInvariants(DerivedSubgroup(g)),"\n");
for E1 in [[],[(b^-1*t/b)^3,p[k]^3],[(b^-1*t/b)^3,p[k]^3,(a*b)^6,(a*b*a/b)^6]] do
 stats:=ACEStats([a,b],Concatenation(R,E1),[]: hard,wo:=cap,silent);
 Print(stats.index," ",stats.maxcosets,"\n");
od;
end;;
CheckTri(2,4000000);CheckTri(3,4000000);CheckTri(4,12000000);
QUIT;
