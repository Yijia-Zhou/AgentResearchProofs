import PN4.Global
import BankGroup000052
import Merge1824104
namespace PN4.Archive.Merge1819130
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,12288),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,12288),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,0),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk1680.safe PN4.BankArchive.Chunk1681.safe) PN4.BankArchive.Chunk1682.safe) PN4.Archive.Merge1824104.safe)
#print axioms safe
end PN4.Archive.Merge1819130
