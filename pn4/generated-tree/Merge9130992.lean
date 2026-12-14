import PN4.Global
import Merge9130993
import BankGroup000263
namespace PN4.Archive.Merge9130992
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(0,5120),(0,8192),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(0,5120),(0,8192),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge9130993.safe (split_safe (b := [(0,8192),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-16384,-8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8430.safe PN4.BankArchive.Chunk8431.safe) (split_safe (b := [(0,8192),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-16384,-8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk8432.safe PN4.BankArchive.Chunk8433.safe)))
#print axioms safe
end PN4.Archive.Merge9130992
