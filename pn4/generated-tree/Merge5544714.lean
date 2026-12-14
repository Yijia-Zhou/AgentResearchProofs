import PN4.Global
import BankGroup000155
import Merge5547194
namespace PN4.Archive.Merge5544714
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4977.safe PN4.BankArchive.Chunk4978.safe) PN4.Archive.Merge5547194.safe)
#print axioms safe
end PN4.Archive.Merge5544714
