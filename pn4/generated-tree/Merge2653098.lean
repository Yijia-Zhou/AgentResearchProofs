import PN4.Global
import Merge2653099
import BankGroup000079
import BankGroup000080
namespace PN4.Archive.Merge2653098
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge2653099.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2555.safe PN4.BankArchive.Chunk2556.safe) PN4.BankArchive.Chunk2557.safe) (split_safe (b := [(12288,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2558.safe PN4.BankArchive.Chunk2559.safe) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2560.safe PN4.BankArchive.Chunk2561.safe))))
#print axioms safe
end PN4.Archive.Merge2653098
