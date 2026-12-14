import PN4.Global
import BankGroup000173
namespace PN4.Archive.Merge6125990
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5541.safe (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk5542.safe PN4.BankArchive.Chunk5543.safe) (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk5544.safe (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk5545.safe PN4.BankArchive.Chunk5546.safe))))
#print axioms safe
end PN4.Archive.Merge6125990
