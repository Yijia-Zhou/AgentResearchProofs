import PN4.Global
import BankGroup000343
import Merge11930633
namespace PN4.Archive.Merge11928897
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(0,8192),(0,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(0,8192),(0,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk10985.safe PN4.Archive.Merge11930633.safe)
#print axioms safe
end PN4.Archive.Merge11928897
