import PN4.Global
import BankGroup000173
namespace PN4.Archive.Merge6133497
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-10240,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk5547.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk5548.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(-5120,0),(-16384,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk5549.safe PN4.BankArchive.Chunk5550.safe)))
#print axioms safe
end PN4.Archive.Merge6133497
