import PN4.Global
import BankGroup000237
namespace PN4.Archive.Merge8276108
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(0,10240),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,10240),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk7596.safe PN4.BankArchive.Chunk7597.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-16384,-8192),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk7598.safe PN4.BankArchive.Chunk7599.safe))
#print axioms safe
end PN4.Archive.Merge8276108
