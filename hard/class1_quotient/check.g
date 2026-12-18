Read("Q.g");
if a^3 <> () or a*b*a*b^3*a*b^-2 <> () or Size(Group(a,b)) <> 2294218080 then Error("unexpected quotient"); fi;
Print("relators hold: ",a^3=() and a*b*a*b^3*a*b^-2=(),"\n");
Print("order: ",Size(Group(a,b)),"  degree: ",LargestMovedPoint(Group(a,b)),"\n");
Print("orders of a, b, ab: ",[Order(a),Order(b),Order(a*b)],"\n");
QUIT;
