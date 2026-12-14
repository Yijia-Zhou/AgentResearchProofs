import PN4.Global
import BankGroup000059
import Merge2098069
namespace PN4.Archive.Merge2092837
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(-8192,0),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,-5120),(-8192,0),(-8192,0),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk1903.safe PN4.BankArchive.Chunk1904.safe) PN4.BankArchive.Chunk1905.safe) PN4.BankArchive.Chunk1906.safe) PN4.Archive.Merge2098069.safe)
#print axioms safe
end PN4.Archive.Merge2092837
