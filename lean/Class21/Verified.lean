import Class21.Assemble
import Class21.EdgeCheck
import Class21.FaceCheck
import Class21.VertexCheck

namespace Class21

theorem consistent : Consistent :=
  consistency Cert.edges Cert.faces Cert.vertices

theorem unbounded (l : List K) : ¬ ∀ g, g ∈ l :=
  kernel_infinite consistent l

end Class21
