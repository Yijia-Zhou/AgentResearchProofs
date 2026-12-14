import PN4.Global
import BankGroup000216
namespace PN4.Archive.Merge7552549
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(8192,16384),(0,10240),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,10240),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(0,5120),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk6912.safe PN4.BankArchive.Chunk6913.safe) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(8192,16384),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk6914.safe PN4.BankArchive.Chunk6915.safe) PN4.BankArchive.Chunk6916.safe))
#print axioms safe
end PN4.Archive.Merge7552549
