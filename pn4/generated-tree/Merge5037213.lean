import PN4.Global
import Merge5037214
import BankGroup000146
namespace PN4.Archive.Merge5037213
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge5037214.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk4697.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,0),(-8192,0),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk4698.safe PN4.BankArchive.Chunk4699.safe)) PN4.BankArchive.Chunk4700.safe))
#print axioms safe
end PN4.Archive.Merge5037213
