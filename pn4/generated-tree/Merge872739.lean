import PN4.Global
import BankGroup000024
import BankGroup000025
namespace PN4.Archive.Merge872739
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(8192,16384),(-10240,0),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-10240,0),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-10240,-5120),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk798.safe PN4.BankArchive.Chunk799.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-5120,0),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-5120,0),(-16384,-8192),(-16384,-8192),(-4736,4736),(-4736,0)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk800.safe PN4.BankArchive.Chunk801.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(-5120,0),(-16384,-8192),(-16384,-8192),(-4736,4736),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk802.safe PN4.BankArchive.Chunk803.safe)))
#print axioms safe
end PN4.Archive.Merge872739
