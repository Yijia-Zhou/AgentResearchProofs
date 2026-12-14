import PN4.Global
import Merge3891721
import BankGroup000110
namespace PN4.Archive.Merge3891720
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,10240),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,10240),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge3891721.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk3549.safe PN4.BankArchive.Chunk3550.safe))
#print axioms safe
end PN4.Archive.Merge3891720
