import PN4.Global
import Merge8537677
import BankGroup000247
import BankGroup000248
namespace PN4.Archive.Merge8537676
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge8537677.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk7931.safe PN4.BankArchive.Chunk7932.safe) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk7933.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk7934.safe (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-2368,0),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk7935.safe PN4.BankArchive.Chunk7936.safe)) PN4.BankArchive.Chunk7937.safe)) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-4096,0),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk7938.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-4096,0),(12288,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk7939.safe PN4.BankArchive.Chunk7940.safe)))))
#print axioms safe
end PN4.Archive.Merge8537676
