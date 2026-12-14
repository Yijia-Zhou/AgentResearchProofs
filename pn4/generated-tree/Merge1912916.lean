import PN4.Global
import Merge1912917
import BankGroup000056
import BankGroup000057
namespace PN4.Archive.Merge1912916
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (0:Fin 8) PN4.Archive.Merge1912917.safe (split_safe (b := [(12288,16384),(0,5120),(0,8192),(-5120,0),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (4:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(0,8192),(-5120,0),(-8192,-4096),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1823.safe (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(-16384,-12288),(0,4736),(0,2368)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk1824.safe PN4.BankArchive.Chunk1825.safe) PN4.BankArchive.Chunk1826.safe) PN4.BankArchive.Chunk1827.safe)) (split_safe (b := [(12288,16384),(0,5120),(0,8192),(-5120,0),(-4096,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk1828.safe (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-16384,-8192),(0,4736),(0,4736)]) (by decide +kernel) (5:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(4096,8192),(-5120,0),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk1829.safe PN4.BankArchive.Chunk1830.safe) PN4.BankArchive.Chunk1831.safe))))
#print axioms safe
end PN4.Archive.Merge1912916
