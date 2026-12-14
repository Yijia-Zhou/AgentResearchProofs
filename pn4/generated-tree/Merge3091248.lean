import PN4.Global
import Merge3091249
import BankGroup000090
import BankGroup000091
namespace PN4.Archive.Merge3091248
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,12288),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,12288),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge3091249.safe (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,0),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (1:Fin 8) PN4.BankArchive.Chunk2905.safe (split_safe (b := [(8192,12288),(2560,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk2906.safe (split_safe (b := [(8192,12288),(2560,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(-2368,0),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,12288),(2560,5120),(12288,16384),(-5120,0),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2907.safe PN4.BankArchive.Chunk2908.safe) PN4.BankArchive.Chunk2909.safe))) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-4096,0),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk2910.safe (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-4096,0),(-16384,-12288),(-2368,0),(0,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2911.safe PN4.BankArchive.Chunk2912.safe))) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-5120,0),(-8192,0),(-12288,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2913.safe PN4.BankArchive.Chunk2914.safe)))
#print axioms safe
end PN4.Archive.Merge3091248
