import PN4.Global
import BankGroup000124
namespace PN4.Archive.Merge4407069
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,10240),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-8192,0),(-8192,0),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-8192,0),(-8192,0),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk3969.safe PN4.BankArchive.Chunk3970.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(0,5120),(-8192,0),(-8192,0),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk3971.safe PN4.BankArchive.Chunk3972.safe)) PN4.BankArchive.Chunk3973.safe)
#print axioms safe
end PN4.Archive.Merge4407069
