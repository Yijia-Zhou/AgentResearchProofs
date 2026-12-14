import PN4.Global
import BankGroup000276
import Merge9643993
namespace PN4.Archive.Merge9639503
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(0,8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8855.safe PN4.BankArchive.Chunk8856.safe) PN4.BankArchive.Chunk8857.safe) PN4.Archive.Merge9643993.safe)
#print axioms safe
end PN4.Archive.Merge9639503
