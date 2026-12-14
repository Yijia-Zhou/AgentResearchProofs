import PN4.Global
import Merge3373949
import BankGroup000098
namespace PN4.Archive.Merge3373948
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,12288),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-12288),(0,4736),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,12288),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge3373949.safe (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,0),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(0,2368),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk3144.safe (split_safe (b := [(8192,12288),(2560,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(0,2368),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,12288),(2560,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(0,2368),(0,2368)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk3145.safe PN4.BankArchive.Chunk3146.safe) PN4.BankArchive.Chunk3147.safe)) PN4.BankArchive.Chunk3148.safe) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-4096,0),(-16384,-12288),(0,2368),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk3149.safe PN4.BankArchive.Chunk3150.safe) PN4.BankArchive.Chunk3151.safe)))
#print axioms safe
end PN4.Archive.Merge3373948
