import PN4.Global
import BankGroup000376
namespace PN4.Archive.Merge13059251
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(8192,16384),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk12056.safe PN4.BankArchive.Chunk12057.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(8192,16384),(0,8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk12058.safe PN4.BankArchive.Chunk12059.safe)) PN4.BankArchive.Chunk12060.safe)
#print axioms safe
end PN4.Archive.Merge13059251
