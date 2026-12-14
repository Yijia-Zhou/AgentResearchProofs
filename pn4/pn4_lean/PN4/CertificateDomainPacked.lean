import PN4.CertificateDomain

namespace PN4.Certificate.Domain
/-- In order: 8-bit reason, sixteen signed 16-bit endpoints biased by 32768,
then the preorder byte offset. Decoding is shared by the checker and statement. -/
def packedBounds (p : Nat) (j : Fin 8) : Int × Int :=
  (((p >>> (8+32*j.val)) % 65536 : Int)-32768,
   ((p >>> (24+32*j.val)) % 65536 : Int)-32768)

def decodeTest (r : Nat) : Option Test :=
  if 1 ≤ r && r ≤ 3 then some (.disk ⟨(r-1)%3,by omega⟩)
  else if 4 ≤ r && r ≤ 5 then some (.sector ⟨(r-4)%2,by omega⟩)
  else if 6 ≤ r && r ≤ 8 then some (.computational ⟨(r-6)%3,by omega⟩)
  else if r=9 then some .large
  else if 10 ≤ r && r ≤ 34 then some (.column ⟨((r-10)/5)%5,by omega⟩ ⟨(r-10)%5,by omega⟩)
  else none

def verifyPacked (p : Nat) : Bool :=
  match decodeTest (p%256) with
  | none => false
  | some t => check (List.ofFn (packedBounds p)) t

theorem packed_excludes {p : Nat} (ok : verifyPacked p = true) {x : Fin 8 → ℝ}
    (hx : contains (List.ofFn (packedBounds p)) x) : ¬ Eligible x := by
  unfold verifyPacked at ok
  split at ok
  · contradiction
  · exact check_excludes ok hx

end PN4.Certificate.Domain
