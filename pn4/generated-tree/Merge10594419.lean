import PN4.Global
import Merge10594420
import BankGroup000310
namespace PN4.Archive.Merge10594419
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) PN4.Archive.Merge10594420.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(0,8192),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk9923.safe (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(0,8192),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk9924.safe PN4.BankArchive.Chunk9925.safe)))
#print axioms safe
end PN4.Archive.Merge10594419
