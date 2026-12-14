import PN4.Global
import BankGroup000238
namespace PN4.Archive.Merge8318957
open Certificate
attribute [local irreducible] BoxSafe
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def input : Box := [(8192,16384),(5120,10240),(8192,16384),(0,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]
theorem safe : BoxSafe input := (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(0,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (3:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(0,5120),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) PN4.BankArchive.Chunk7629.safe PN4.BankArchive.Chunk7630.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(-16384,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (4:Fin 8) PN4.BankArchive.Chunk7631.safe (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(-12288,-8192),(8192,16384),(-4736,4736),(-4736,4736)]) (by decide +kernel) (6:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(-12288,-8192),(8192,16384),(-4736,0),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk7632.safe PN4.BankArchive.Chunk7633.safe) (split_safe (b := [(8192,16384),(5120,10240),(8192,16384),(5120,10240),(-12288,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (2:Fin 8) (split_safe (b := [(8192,16384),(5120,10240),(8192,12288),(5120,10240),(-12288,-8192),(8192,16384),(0,4736),(-4736,4736)]) (by decide +kernel) (7:Fin 8) PN4.BankArchive.Chunk7634.safe PN4.BankArchive.Chunk7635.safe) PN4.BankArchive.Chunk7636.safe))))
#print axioms safe
end PN4.Archive.Merge8318957
