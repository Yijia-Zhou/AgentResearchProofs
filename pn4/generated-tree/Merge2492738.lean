import PN4.Global
import Merge2492739
import BankGroup000073
namespace PN4.Archive.Merge2492738
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (2:Fin 8) PN4.Archive.Merge2492739.safe (split_safe (b := [(8192,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (0:Fin 8) (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2355.safe (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk2356.safe (split_safe (b := [(8192,12288),(0,5120),(12288,16384),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk2357.safe PN4.BankArchive.Chunk2358.safe))) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk2359.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,4736)]) (by decide +kernel) (7:Fin 8) (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]) (by decide +kernel) (3:Fin 8) PN4.BankArchive.Chunk2360.safe (split_safe (b := [(12288,16384),(0,5120),(12288,16384),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]) (by decide +kernel) (1:Fin 8) (split_safe (b := [(12288,16384),(0,2560),(12288,16384),(-7680,-5120),(-8192,-4096),(-16384,-12288),(-2368,0),(0,2368)]) (by decide +kernel) (2:Fin 8) PN4.BankArchive.Chunk2361.safe PN4.BankArchive.Chunk2362.safe) PN4.BankArchive.Chunk2363.safe)) PN4.BankArchive.Chunk2364.safe))))
#print axioms safe
end PN4.Archive.Merge2492738
