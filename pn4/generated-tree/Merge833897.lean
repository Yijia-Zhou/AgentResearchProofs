import PN4.Global
import BankGroup000023
import BankGroup000024
namespace PN4.Archive.Merge833897
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk764.safe (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(-8192,0),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk765.safe PN4.BankArchive.Chunk766.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(-8192,0),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk767.safe PN4.BankArchive.Chunk768.safe)))
#print axioms safe
end PN4.Archive.Merge833897
