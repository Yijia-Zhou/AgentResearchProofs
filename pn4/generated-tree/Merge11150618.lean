import PN4.Global
import BankGroup000320
import Merge11159348
namespace PN4.Archive.Merge11150618
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-10240,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10255.safe PN4.BankArchive.Chunk10256.safe) PN4.BankArchive.Chunk10257.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10258.safe PN4.BankArchive.Chunk10259.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10260.safe PN4.BankArchive.Chunk10261.safe))) PN4.Archive.Merge11159348.safe)
#print axioms safe
end PN4.Archive.Merge11150618
