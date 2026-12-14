import PN4.Global
import Merge3234870
import BankGroup000095
namespace PN4.Archive.Merge3234869
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge3234870.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-5120,0),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-8192,-4096),(-12288,-8192),(0,2368),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk3053.safe PN4.BankArchive.Chunk3054.safe) PN4.BankArchive.Chunk3055.safe) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-5120,0),(-4096,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk3056.safe PN4.BankArchive.Chunk3057.safe)) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(-5120,0),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk3058.safe PN4.BankArchive.Chunk3059.safe)) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-5120,0),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-5120,0),(-8192,-4096),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3060.safe PN4.BankArchive.Chunk3061.safe) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-5120,0),(-4096,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3062.safe PN4.BankArchive.Chunk3063.safe))))
#print axioms safe
end PN4.Archive.Merge3234869
