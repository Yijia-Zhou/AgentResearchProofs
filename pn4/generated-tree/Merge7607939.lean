import PN4.Global
import BankGroup000217
namespace PN4.Archive.Merge7607939
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk6952.safe PN4.BankArchive.Chunk6953.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6954.safe PN4.BankArchive.Chunk6955.safe)) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6956.safe PN4.BankArchive.Chunk6957.safe) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(0,5120),(-16384,-8192),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk6958.safe PN4.BankArchive.Chunk6959.safe))) (split_safe (b := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk6960.safe PN4.BankArchive.Chunk6961.safe))
#print axioms safe
end PN4.Archive.Merge7607939
