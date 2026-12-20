import Crown.Book
/-! Class 1 numerical hints. -/
namespace Crown.Frame.One
def prices : Book := priceBook (Packet.read (include_str "../cert/prices1.txt"))
end Crown.Frame.One
