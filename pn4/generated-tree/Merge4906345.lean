import PN4.Global
import BankGroup000138
namespace PN4.Archive.Merge4906345
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4425.safe PN4.BankArchive.Chunk4426.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk4427.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(-8192,0),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk4428.safe PN4.BankArchive.Chunk4429.safe))) PN4.BankArchive.Chunk4430.safe)
#print axioms safe
end PN4.Archive.Merge4906345
