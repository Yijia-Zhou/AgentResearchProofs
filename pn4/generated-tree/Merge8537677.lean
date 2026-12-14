import PN4.Global
import BankGroup000244
import Merge8548129
namespace PN4.Archive.Merge8537677
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(8192,12288),(0,2560),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk7832.safe PN4.BankArchive.Chunk7833.safe) PN4.BankArchive.Chunk7834.safe) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(5120,10240),(-4096,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk7835.safe PN4.BankArchive.Chunk7836.safe)) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(5120,10240),(-8192,-4096),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk7837.safe PN4.BankArchive.Chunk7838.safe) PN4.BankArchive.Chunk7839.safe)) PN4.Archive.Merge8548129.safe)
#print axioms safe
end PN4.Archive.Merge8537677
