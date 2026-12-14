import PN4.Global
import BankGroup000137
import BankGroup000138
namespace PN4.Archive.Merge4886923
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk4409.safe PN4.BankArchive.Chunk4410.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk4411.safe PN4.BankArchive.Chunk4412.safe)) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk4413.safe PN4.BankArchive.Chunk4414.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk4415.safe PN4.BankArchive.Chunk4416.safe))) PN4.BankArchive.Chunk4417.safe)
#print axioms safe
end PN4.Archive.Merge4886923
