LoadPackage("ace");;
F:=FreeGroup("x","y","z");;x:=F.1;;y:=F.2;;z:=F.3;;
rels:=[x*y^4/z,y*z^4/x,z*x^4/y];;w:=x*y/x/y;;
c:=i->x^i*w/x^i;;
checks:=[w^2,(c(0)*c(1)*c(2)*c(3))^2,(c(0)*c(1)*c(2)*c(3))/(z^-1*w*z)];;
for ex in [[],checks] do
 for j in [4,5,6,7,8,9,10,11,12,15,19,24] do
  st:=ACEStats([x,y,z],Concatenation(rels,ex),List([0..j-1],c): hard, wo:=2000000,silent);;
  Print(Length(ex)," ",j," ",st.index," ",st.maxcosets,"\n");
 od;
od;QUIT;
