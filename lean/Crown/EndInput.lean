import Crown.FourCases
namespace Crown.Frame.One
def ends : Ends :=
  ⟨Std.HashMap.ofList ((Packet.read (include_str "../cert/starts1.txt")).map unpack),
   Std.HashMap.ofList ((Packet.read (include_str "../cert/stops1.txt")).map unpack)⟩
end Crown.Frame.One
