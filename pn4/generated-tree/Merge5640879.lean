import PN4.Global
import BankGroup000158
namespace PN4.Archive.Merge5640879
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5074.safe PN4.BankArchive.Chunk5075.safe)
#print axioms safe
end PN4.Archive.Merge5640879
