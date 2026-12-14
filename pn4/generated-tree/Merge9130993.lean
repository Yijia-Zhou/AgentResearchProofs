import PN4.Global
import Merge9130994
import BankGroup000263
namespace PN4.Archive.Merge9130993
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (0:Fin 8) PN4.Archive.Merge9130994.safe (split_safe (b := [(4096,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(4096,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8426.safe PN4.BankArchive.Chunk8427.safe) (split_safe (b := [(4096,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8428.safe PN4.BankArchive.Chunk8429.safe)))
#print axioms safe
end PN4.Archive.Merge9130993
