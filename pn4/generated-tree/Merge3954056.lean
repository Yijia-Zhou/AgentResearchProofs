import PN4.Global
import Merge3954057
import BankGroup000122
namespace PN4.Archive.Merge3954056
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(0,10240),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(0,10240),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge3954057.safe (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3918.safe PN4.BankArchive.Chunk3919.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3920.safe PN4.BankArchive.Chunk3921.safe)) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3922.safe PN4.BankArchive.Chunk3923.safe) (split_safe (b := [(0,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk3924.safe PN4.BankArchive.Chunk3925.safe))))
#print axioms safe
end PN4.Archive.Merge3954056
