import PN4.Global
import BankGroup000174
import Merge6185761
namespace PN4.Archive.Merge6182011
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(-8192,0),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(-8192,0),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk5587.safe PN4.BankArchive.Chunk5588.safe) PN4.BankArchive.Chunk5589.safe) PN4.Archive.Merge6185761.safe)
#print axioms safe
end PN4.Archive.Merge6182011
