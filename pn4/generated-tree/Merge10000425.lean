import PN4.Global
import BankGroup000286
namespace PN4.Archive.Merge10000425
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(0,10240),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,10240),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(0,8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(0,8192),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9168.safe PN4.BankArchive.Chunk9169.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(0,8192),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9170.safe PN4.BankArchive.Chunk9171.safe)) PN4.BankArchive.Chunk9172.safe)
#print axioms safe
end PN4.Archive.Merge10000425
