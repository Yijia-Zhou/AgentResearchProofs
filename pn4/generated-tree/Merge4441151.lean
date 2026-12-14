import PN4.Global
import BankGroup000124
import BankGroup000125
namespace PN4.Archive.Merge4441151
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk3999.safe PN4.BankArchive.Chunk4000.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk4001.safe PN4.BankArchive.Chunk4002.safe)) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk4003.safe PN4.BankArchive.Chunk4004.safe))
#print axioms safe
end PN4.Archive.Merge4441151
