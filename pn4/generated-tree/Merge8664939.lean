import PN4.Global
import Merge8664940
import BankGroup000250
import BankGroup000251
namespace PN4.Archive.Merge8664939
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge8664940.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,12288),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk8030.safe PN4.BankArchive.Chunk8031.safe) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8032.safe PN4.BankArchive.Chunk8033.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,2368),(-4736,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk8034.safe PN4.BankArchive.Chunk8035.safe) PN4.BankArchive.Chunk8036.safe) PN4.BankArchive.Chunk8037.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-4096,0),(12288,16384),(0,4736),(-4736,0)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk8038.safe PN4.BankArchive.Chunk8039.safe)))))
#print axioms safe
end PN4.Archive.Merge8664939
