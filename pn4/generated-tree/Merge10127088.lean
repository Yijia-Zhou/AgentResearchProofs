import PN4.Global
import Merge10127089
import BankGroup000293
namespace PN4.Archive.Merge10127088
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,10240),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,10240),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge10127089.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk9394.safe PN4.BankArchive.Chunk9395.safe))
#print axioms safe
end PN4.Archive.Merge10127088
