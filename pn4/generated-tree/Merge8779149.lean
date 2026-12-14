import PN4.Global
import Merge8779150
import BankGroup000254
namespace PN4.Archive.Merge8779149
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge8779150.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8134.safe PN4.BankArchive.Chunk8135.safe) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8136.safe PN4.BankArchive.Chunk8137.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(0,2368)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk8138.safe PN4.BankArchive.Chunk8139.safe) PN4.BankArchive.Chunk8140.safe) PN4.BankArchive.Chunk8141.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-4096,0),(12288,16384),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk8142.safe PN4.BankArchive.Chunk8143.safe)))))
#print axioms safe
end PN4.Archive.Merge8779149
