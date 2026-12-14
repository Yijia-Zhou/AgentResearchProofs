import PN4.Global
import BankGroup000251
import Merge8787530
namespace PN4.Archive.Merge8779150
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(-4736,0),(0,2368)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk8040.safe PN4.BankArchive.Chunk8041.safe) PN4.BankArchive.Chunk8042.safe) PN4.BankArchive.Chunk8043.safe) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8044.safe PN4.BankArchive.Chunk8045.safe)) PN4.Archive.Merge8787530.safe)
#print axioms safe
end PN4.Archive.Merge8779150
