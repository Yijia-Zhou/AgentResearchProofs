import PN4.Global
import PN4.JoinExample.Chunk000001
import PN4.JoinExample.Chunk000002
namespace PN4.Archive
attribute [local irreducible] BoxSafe
theorem node6 : BoxSafe [(0,8192),(0,5120),(0,8192),(-10240,-5120),(-16384,-12288),(-12288,-8192),(-4736,0),(-4736,0)] :=
  split_safe (by decide +kernel) 0 PN4.Archive.Chunk1.safe PN4.Archive.Chunk2.safe
#print axioms node6
end PN4.Archive
