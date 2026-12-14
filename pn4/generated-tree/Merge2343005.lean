import PN4.Global
import Merge2343006
import BankGroup000070
import BankGroup000071
namespace PN4.Archive.Merge2343005
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-16384,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (5:Fin 8) PN4.Archive.Merge2343006.safe (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(-10240,-5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk2268.safe (split_safe (b := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(-2368,0)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2269.safe PN4.BankArchive.Chunk2270.safe)) PN4.BankArchive.Chunk2271.safe) (split_safe (b := [(8192,16384),(0,5120),(8192,12288),(-10240,-5120),(-4096,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk2272.safe PN4.BankArchive.Chunk2273.safe)) (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (0:Fin 8) PN4.BankArchive.Chunk2274.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,0),(-12288,-8192),(-4736,0),(-4736,0)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk2275.safe PN4.BankArchive.Chunk2276.safe))))
#print axioms safe
end PN4.Archive.Merge2343005
