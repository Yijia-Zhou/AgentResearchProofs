import PN4.Global
import BankGroup000320
namespace PN4.Archive.Merge11138503
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-10240,-5120),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk10245.safe PN4.BankArchive.Chunk10246.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10247.safe PN4.BankArchive.Chunk10248.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(-4736,0),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10249.safe PN4.BankArchive.Chunk10250.safe)) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10251.safe PN4.BankArchive.Chunk10252.safe) (split_safe (b := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(0,8192),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk10253.safe PN4.BankArchive.Chunk10254.safe))))
#print axioms safe
end PN4.Archive.Merge11138503
