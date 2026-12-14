import PN4.Global
import BankGroup000248
import Merge8672528
namespace PN4.Archive.Merge8664940
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(0,2368),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk7941.safe PN4.BankArchive.Chunk7942.safe) PN4.BankArchive.Chunk7943.safe) PN4.BankArchive.Chunk7944.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-4096,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk7945.safe PN4.BankArchive.Chunk7946.safe)) PN4.Archive.Merge8672528.safe)
#print axioms safe
end PN4.Archive.Merge8664940
