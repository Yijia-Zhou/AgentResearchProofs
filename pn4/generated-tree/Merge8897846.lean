import PN4.Global
import Merge8897847
import BankGroup000257
namespace PN4.Archive.Merge8897846
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge8897847.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk8231.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk8232.safe PN4.BankArchive.Chunk8233.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,0),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(0,2368)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk8234.safe PN4.BankArchive.Chunk8235.safe) PN4.BankArchive.Chunk8236.safe) PN4.BankArchive.Chunk8237.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(5120,10240),(-4096,0),(12288,16384),(0,4736),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk8238.safe PN4.BankArchive.Chunk8239.safe)))))
#print axioms safe
end PN4.Archive.Merge8897846
