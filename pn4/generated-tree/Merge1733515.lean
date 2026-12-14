import PN4.Global
import BankGroup000050
import Merge1740917
namespace PN4.Archive.Merge1733515
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(0,4096),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk1604.safe PN4.BankArchive.Chunk1605.safe) (split_safe (b := [(8192,12288),(0,5120),(0,4096),(-5120,0),(-4096,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.BankArchive.Chunk1606.safe PN4.BankArchive.Chunk1607.safe)) (split_safe (b := [(12288,16384),(0,5120),(0,4096),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk1608.safe PN4.BankArchive.Chunk1609.safe)) PN4.Archive.Merge1740917.safe)
#print axioms safe
end PN4.Archive.Merge1733515
