import PN4.Global
import BankGroup000301
import BankGroup000302
namespace PN4.Archive.Merge10472158
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9661.safe PN4.BankArchive.Chunk9662.safe) PN4.BankArchive.Chunk9663.safe) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,10240),(8192,16384),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(0,5120),(8192,16384),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9664.safe PN4.BankArchive.Chunk9665.safe) (split_safe (b := [(0,8192),(0,5120),(8192,16384),(5120,10240),(8192,16384),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9666.safe (split_safe (b := [(0,8192),(0,5120),(8192,16384),(5120,10240),(8192,16384),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk9667.safe PN4.BankArchive.Chunk9668.safe))))
#print axioms safe
end PN4.Archive.Merge10472158
