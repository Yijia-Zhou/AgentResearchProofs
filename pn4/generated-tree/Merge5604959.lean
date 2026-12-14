import PN4.Global
import BankGroup000157
namespace PN4.Archive.Merge5604959
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5046.safe (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5047.safe PN4.BankArchive.Chunk5048.safe))
#print axioms safe
end PN4.Archive.Merge5604959
