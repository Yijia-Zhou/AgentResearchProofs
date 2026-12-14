import PN4.Global
import Merge2802820
import BankGroup000084
namespace PN4.Archive.Merge2802819
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge2802820.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk2689.safe PN4.BankArchive.Chunk2690.safe) PN4.BankArchive.Chunk2691.safe) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2692.safe PN4.BankArchive.Chunk2693.safe)) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk2694.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2695.safe PN4.BankArchive.Chunk2696.safe))))
#print axioms safe
end PN4.Archive.Merge2802819
