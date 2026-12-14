import PN4.CrossLeafFinishSound
import PN4.CrossLeafShape

namespace PN4.CrossLeaf.Full
open PN4.Certificate

/-- Final scalar test on the exact real chart box decoded by the independent
bank glue. No equality to an external state or to an external margin is assumed. -/
theorem atBox_finish_of_positive (n : Nat) (ms hs : List Nat) (i : Fin n)
    (w e : Nat) (d : Fin 8 → Int) (rad : Nat)
    (hm : ∀ j, |atMid ms i.val j| ≤ 16384)
    (hr : cSqrt ((widthNorm (fun j => slot (hs.getD j.val 0) i.val)):Int) = (rad:Int))
    (hSq : widthNorm (fun j => slot (hs.getD j.val 0) i.val) ≤ rad^2)
    (hp : 0 < exactMargin (looseNorm (atMid ms i.val)) (widthNorm (fun j => slot (hs.getD j.val 0) i.val))
      rad ((e:Int)-14*w) (exactPenalty (atMid ms i.val) (atWidth hs i.val) d w)) :
    PN4.StrictFinish.finish (atBox n ms hs i) w ((e:Int)-14*w) d true = true := by
  let h := fun j : Fin 8 => slot (hs.getD j.val 0) i.val
  have hsum : (∑ j, (atWidth hs i.val j)^2) = (widthNorm h:Int) := by
    simp [atWidth,widthNorm,h]
  apply finish_of_margin _ _ _ _ rad
  · intro j
    simp only [atBox_mid,atBox_width,atBox_get,le_refl,and_true]
    simpa [mag] using hm j
  · simp only [atBox_width,hsum];exact hr
  · exact Int.natCast_nonneg _
  · simp only [atBox_width,hsum];exact_mod_cast hSq
  · have M : StrictFast.mid (atBox n ms hs i) = atMid ms i.val :=
      funext (fun j => atBox_mid n ms hs i j)
    have W : StrictFast.width (atBox n ms hs i) = atWidth hs i.val :=
      funext (fun j => atBox_width n ms hs i j)
    simpa only [M,W,hsum,tickNorm_cast] using hp

end PN4.CrossLeaf.Full
