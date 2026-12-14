import PN4.Global
import BankGroup000108
namespace PN4.Archive.Merge3886107
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk3471.safe PN4.BankArchive.Chunk3472.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk3473.safe PN4.BankArchive.Chunk3474.safe)) PN4.BankArchive.Chunk3475.safe)
#print axioms safe
end PN4.Archive.Merge3886107
