import PN4.Global
import BankGroup000327
namespace PN4.Archive.Merge11384993
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,-5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk10481.safe PN4.BankArchive.Chunk10482.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10483.safe PN4.BankArchive.Chunk10484.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10485.safe PN4.BankArchive.Chunk10486.safe)) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk10487.safe (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk10488.safe (split_safe (b := [(4096,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(8192,16384),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10489.safe PN4.BankArchive.Chunk10490.safe)))))
#print axioms safe
end PN4.Archive.Merge11384993
