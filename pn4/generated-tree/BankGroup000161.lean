import CrossFrames2410496
import CrossFrames2412544
import CrossFrames2414592
import CrossFrames2416640
import CrossFrames2418688
import CrossFrames2420736
import CrossFrames2422784
import DomainBlock00205
import DomainBlock00206
import DomainBlock00207
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData028
namespace PN4.BankArchive.Chunk5152
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5724602; DFS class starts [2411574, 421379, 29381]; lengths [83, 101, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(-8192,-4096),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783661902815696434440735334317485826091842321530880
private noncomputable def shape : Shape := (BankGlue.unpackShape 367 0x6720945318917968993189179609899531891796899318917960989945093818909381798950938179890938179892095431788917609809860980989316889167098098709809894317809891760980986093880989310989167098098709809894509138728828890931891278688788909531891627888893189126788868897294509189091890951891388920945318916798993189167909899538167989931891679899450913889091386899095138891386899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2411520.mids PN4.CrossLeaf.Archive.CrossStrict2411520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2411520.numeric) 54 83)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1539 101)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5152
namespace PN4.BankArchive.Chunk5153
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5724970; DFS class starts [2411657, 421480, 29381]; lengths [91, 87, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,-2560),(-4096,0),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783753248061812898298505065770267243500022978854912
private noncomputable def shape : Shape := (BankGlue.unpackShape 355 0x1670294513979689813979298398513979881397983984295391883917988295391883918802954139762988629829839688139678298788398413976298298629829839788139768862982983978854293917868882913978839842939170880688882913978688398709294539839853993980529413967989813968982941396798981396898294513988139885139881398867094295885298298094295882958870945829858298094295885298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2411520.mids PN4.CrossLeaf.Archive.CrossStrict2411520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2411520.numeric) 137 91)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1640 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5153
namespace PN4.BankArchive.Chunk5154
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5725328; DFS class starts [2411748, 421567, 29381]; lengths [138, 128, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-4096,0),(12288,16384),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841945987065325038275260272757414535765640225222470394615709696
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x025431796095889796098098179650948809429989796529829099931796098979688179650984098897965829894317960939298979629809879162909996291409989931796094889796298817964290982989796294889541379625888979625848989379879268881793689658893879688417932609896892645885989609893792887926886881379268987926488968937987926888542317906888798791605848889605888931796888179605898088796882317908887916088968931798817968879688243179068887908879106548848996298906298968931790688879879160488896088943179068887981796024988288098796288831790888179608808879688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2411520.mids PN4.CrossLeaf.Archive.CrossStrict2411520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2411520.numeric) 228 28) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2411776.mids PN4.CrossLeaf.Archive.CrossStrict2411776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2411776.numeric) 0 110))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1727 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5154
namespace PN4.BankArchive.Chunk5155
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5725862; DFS class starts [2411886, 421695, 29381]; lengths [435, 100, 1]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-4096,0),(12288,14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850959188149058398594367806035617508453551051840215175938048
private noncomputable def shape : Shape := (BankGlue.unpackShape 1071 0x431670542988429188298548843929885029488439298802941396888139884392918839298709584885029848802941888439298867095885098093929870985098098167504238798828842388828802431795868979879158648895868931887918841793858838817988423798791088831887818823879838854025188318816888158388823858188138880258388823888402315678878867048880429884887098048886587809858788156748840888784886740288808840258a82880288874098842088808856788788674288842098828874882488813528826788885268882678488788688328825868882310587888088105788768864888587880586788868831658888156886780887886588802315867888586881568867848847888586788813588582883882310888158088588318815868887509429880942938829852046188984388840880880246135879858794883858798963188188941638896891689842368961088891638888238689188675209488488209438884098098520943888409882094381688938189410938890987529829098520984882094388840980983167508804298885048880429884298870958850880429888675809858098709858816754088840238882880288854028828808840231881588818823883880288288750980948854088840268982880288867548842098828852488824098098409887509809852882098488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2411776.mids PN4.CrossLeaf.Archive.CrossStrict2411776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2411776.numeric) 110 146) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412032.mids PN4.CrossLeaf.Archive.CrossStrict2412032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412032.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412288.mids PN4.CrossLeaf.Archive.CrossStrict2412288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412288.numeric) 0 33)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1855 100)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 709 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5155
namespace PN4.BankArchive.Chunk5156
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5726935; DFS class starts [2412321, 421795, 29382]; lengths [50, 43, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,-1280),(-4096,-2048),(14336,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155350571398913695753614080066495701614971823538875416576
private noncomputable def shape : Shape := (BankGlue.unpackShape 185 0x16702941395883981588839429588295880294139529688297883958815396883929839588394291508807888588295188188709394582985880294153983983981588843929588395298298670939298093929189709392980939298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412288.mids PN4.CrossLeaf.Archive.CrossStrict2412288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412288.numeric) 33 50)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1955 43)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5156
namespace PN4.BankArchive.Chunk5157
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5727123; DFS class starts [2412371, 421838, 29382]; lengths [99, 69, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087455961649342041427294983543638081845636593961308724693843968
private noncomputable def shape : Shape := (BankGlue.unpackShape 335 0x02453179609488979609887916450980995809896294989317960948897962988791642979099290989629488953179689798791465889868931794689879879146298984689845179326898264899838792881793268982648898387928851793883881793828838842531790888791065889806898317908887910648898068985317988179608887983179881796288879825318879108883188791088853817888318817888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412288.mids PN4.CrossLeaf.Archive.CrossStrict2412288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412288.numeric) 83 99)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00205.records PN4.Certificate.Domain.DomainBlock00205.all_ok 1998 50) (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 0 19))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5157
namespace PN4.BankArchive.Chunk5158
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5727459; DFS class starts [2412470, 421907, 29382]; lengths [539, 164, 53]. -/
def input : Box := [(0,1024),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548408545790468666905848966002158361574771047760677729623621632
private noncomputable def shape : Shape := (BankGlue.unpackShape 1511 0x2453167045298293985829845839298588045293982939a52982984539298392985839298709458880452982939858298458392985886709398093941898709809398167450279a188238838802a1a38823798a387818850288288027938818823888450a2a318815888a50238a1882388802a138882381883818874509298092938850980929845026a9188238868802a1a68923689a638188850288288026388918828867420958388518910989209858824095388381a95098098451098910989581098972945888240958189580984581098958813670429391588829398439298392980429139a395882939158884392915888392987094392988042913958882939843929839867420a35aa5aa05aa5318878a178a38820579a79a385880518818858842a0a5aa20a35a85aa051aa1a38853818813888740929318858809298402a15aa5aa236a96a9615aa38588385880256a96a9518818823865889588367291892913948897098291896724091385889091894109388910989240913588a909138588941093858891098972941098982409138689909841098910989531674088840582988088740988408886784098878816745088028885884502888023888288580884758098508802888785886742588884258098858847588258887883167402988840298398088740988402988867842988788167420588808828840253881885882588588028884709802588828878088674209888420981892884729820988788451326745888458108885887488458886788788267458108885884510888102a8388388581887458188845810888588674884588878588326788882671891488978189678881326741088884138088810888748841088887688618882674150887885881588841502a838802a83885388388150880885887415888188415088088588108886741888410888874884188832678888267189143888978189678885132678878868824678878868867888328826788881326788788788274688864188887868832882678888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412288.mids PN4.CrossLeaf.Archive.CrossStrict2412288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412288.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412544.mids PN4.CrossLeaf.Archive.CrossStrict2412544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412544.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412800.mids PN4.CrossLeaf.Archive.CrossStrict2412800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412800.numeric) 0 209)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 19 164)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 710 53)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5158
namespace PN4.BankArchive.Chunk5159
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5728970; DFS class starts [2413009, 422071, 29435]; lengths [305, 6, 3]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548408545790468666905848966002158361574771047760677729690731520
private noncomputable def shape : Shape := (BankGlue.unpackShape 627 0x425310673983945888783987868806788881067458382885884538288318820a81885838874588845838688588675884583888784880674588845838288588758845888678588788310673983948878398678880678888106743288205888588382884351088802888520a81088820a81883288258858874386888436886588838867488438288878488067438288843821888382887488438288867887885310678288788678886881670245888848802458388848842888702488880245888848867288208882788813067828878878688672043888808820413858881884880488870248888024188882883786882678088788678882531067888808810678488788678880678878868831067888808810678488478886788806788788688531678888167840888788678881367888678428887883867888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2412800.mids PN4.CrossLeaf.Archive.CrossStrict2412800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2412800.numeric) 209 47) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413056.mids PN4.CrossLeaf.Archive.CrossStrict2413056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413056.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413312.mids PN4.CrossLeaf.Archive.CrossStrict2413312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413312.numeric) 0 2)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 183 6)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 763 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5159
namespace PN4.BankArchive.Chunk5160
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5729597; DFS class starts [2413314, 422077, 29438]; lengths [108, 57, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771283243805269228938077334937399334504964426328936023207198720
private noncomputable def shape : Shape := (BankGlue.unpackShape 329 0x70945293861888293861889529388293880245631790987881794509809858098792989631790987881794096298909879294889563179881479588847988963147988814790988479889451632798827958889638891632798827948889386288951638896891638288938842536108889610794888079889361088896107988079889516387808883868816380288883868825368961889368961889516388881638888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413312.mids PN4.CrossLeaf.Archive.CrossStrict2413312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413312.numeric) 2 108)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 189 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5160
namespace PN4.BankArchive.Chunk5161
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5729926; DFS class starts [2413422, 422134, 29438]; lengths [49, 30, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(-1280,0),(-4096,-2048),(14336,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155350571398913695760260321457468299237842984074091708416
private noncomputable def shape : Shape := (BankGlue.unpackShape 157 0x6720943189517989179893858814093858809588920943158895109688910968893588516889168891409358852688826888095388388972909415889820943189518918953883881409588095889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413312.mids PN4.CrossLeaf.Archive.CrossStrict2413312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413312.numeric) 110 49)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 246 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5161
namespace PN4.BankArchive.Chunk5162
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5730083; DFS class starts [2413471, 422164, 29438]; lengths [168, 40, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-2048,0),(14336,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155350571444586318825138390321258604993070723465822093312
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x3167042958829842982980429518818829588429588298709458880429588298458886709298092987098098167402531887918831887918851881882538838853883880258858825888402531468888146788884688831468886881467888688468885138488388138288388253188108883188108885381883188188025381883818858188258388588740929588092984025638188963818895188188253883885188188025885882588867240958809840980982409538838809588409158890987294098824095880984098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413312.mids PN4.CrossLeaf.Archive.CrossStrict2413312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413312.numeric) 159 97) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413568.mids PN4.CrossLeaf.Archive.CrossStrict2413568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413568.numeric) 0 71))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 276 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5162
namespace PN4.BankArchive.Chunk5163
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5730498; DFS class starts [2413639, 422204, 29438]; lengths [373, 27, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(-2560,0),(-4096,0),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578289232368237674455095223946911753071361636974592
private noncomputable def shape : Shape := (BankGlue.unpackShape 799 0x5413672580888250880148884885887258098825808858862754884018818808854088841023888382880880188188758088548804884882578488740988401881880887588584883627888278882675818958148897588588678588788136758288582488875882588867582488852882408888527888728824888362788886278588788278884137260148881488809188614888188620145885884881438588388388148882014888418881488826741057928879288538838805885880158885188188415023688678883883268882678888023788678883883278882678888502388838802388838850123888813828881023888382880887450981098809588415068968806288968850880880518818851881886701488841888014588848841588818870948801488841888326781897886882671409889140938809897148891409889678109897881367240888824018880884887209882088867240588588088488240518818858188088408887240988488240588588088488367828828862748841898788278488788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413568.mids PN4.CrossLeaf.Archive.CrossStrict2413568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413568.numeric) 71 185) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413824.mids PN4.CrossLeaf.Archive.CrossStrict2413824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413824.numeric) 0 188))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 316 27)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5163
namespace PN4.BankArchive.Chunk5164
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5731297; DFS class starts [2414012, 422231, 29438]; lengths [613, 24, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(-2560,0),(-4096,0),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578289232368237674455095223909132821208404609484800
private noncomputable def shape : Shape := (BankGlue.unpackShape 1273 0x5423107658398588658394885839876886588860788807888176054884238838828858288058429885886054288843288201888108882388388548842882880548842388388288584886705848858805488438288288588705888058488588316705888058288870880588867888167052882488858488502488828802438188848824888750880288850880248882886720888258088875882588823170688860588808867887881670584888058428885887058880584888670588805848887088058883167808878868816758088580488870885808867858878824310763954888395886394529829858839458887688639298806783987887881607453288279878832882790887818853828823883884532018881882017868878818810678888068883201888188201678886881881067888806888532882018881088823801888381088872385884388823488458858843858858870452982985298298294880453288268968832882689688523883882388388423885882886702384588838488384880324881882458858841588858838458887029488802384588843888384883167048880439588880784887886780887881670452882885884588804523883882388388588428887045888488045288288588488670428888042588828848870488804288884317602888028886023848883828802388887688688167024385885884188824388848802453816888381786888538188138884158881588824385885884381888702458884882488802451881885884188824588848867201888820148883881088872088820188883176088860288808867888167024888488402588828802888702888024888488672882088878288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2413824.mids PN4.CrossLeaf.Archive.CrossStrict2413824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2413824.numeric) 188 68) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414080.mids PN4.CrossLeaf.Archive.CrossStrict2414080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414080.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414336.mids PN4.CrossLeaf.Archive.CrossStrict2414336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414336.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414592.mids PN4.CrossLeaf.Archive.CrossStrict2414592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414592.numeric) 0 33))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 343 24)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5164
namespace PN4.BankArchive.Chunk5165
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5732570; DFS class starts [2414625, 422255, 29438]; lengths [143, 115, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-4096,0),(12288,16384),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209600551377179413296824975544937041084295889957724991642419200
private noncomputable def shape : Shape := (BankGlue.unpackShape 515 0x70959294316998699318816898025413679509809896795094880942988936785889679529829891367909896795098098936788967958298941637909439887909429588295889367098098967929418989136790989679094298893678896792989541637958825798798588963828891637985827988963889416327909879827945880987949893689627988916327988279488798938628895423167808896896179058887908891367889675885808893867889231678898617908879891638788938689423160788896896179045888488790488891367808896702888024888288938678892316078889689610794887987989136788967808893867889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414592.mids PN4.CrossLeaf.Archive.CrossStrict2414592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414592.numeric) 33 143)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 367 115)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5165
namespace PN4.BankArchive.Chunk5166
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5733085; DFS class starts [2414768, 422370, 29438]; lengths [75, 72, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(-4096,0),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783753248061826190781287010965512985821093411438592
private noncomputable def shape : Shape := (BankGlue.unpackShape 293 0x67209543817968993816899431891796899381796899450938179890938179895093818909381892095431688916709809878098931891678098788943168891670980987098098931688916709809878098940953189162888931891627888288909531891688913867888972909451891895818920954381689938189438167989938168995094138891890941388913889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414592.mids PN4.CrossLeaf.Archive.CrossStrict2414592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414592.numeric) 176 75)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 482 72)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5166
namespace PN4.BankArchive.Chunk5167
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5733379; DFS class starts [2414843, 422442, 29438]; lengths [849, 133, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797351196308318081275623115310788878577688916279296
private noncomputable def shape : Shape := (BankGlue.unpackShape 1963 0x5137640258188588258858802581885882581885884092598588095928862054188841388813888541888413888138880458188581884581885818804258188588528821888425818858852882188876250418818841881884013879881387983880138798813879838840581885188138885081880188138885920941798894091880918862504138788813888413888138884013788768868838288137887688688387880137886788788386881378867888386885041888418818840138881387888013888138688852041888418880488488204163889816898416388981689840188188018818837624588588458858842098098259858862509809854884882509848854884886724509809809588409588095882509488094189189094588588724598590984098598250980948840980981376204513888138885138881388845188138885138881388840588588501881880188188409258188588209518818850980986204513878881387828885138788813878288845138788813878885138788813878884501881880188138885018813888018813888204513888138885138881388845138881388851881388845018818801881885018818801881887624051379879689388179382689838798513798796883881379879628883879850137987926898388137987968838798017932882689838798137928879628883879845013888138880179881387988501388813888017988138788824095179881793888095179689817938838845091880918850918809179886245013728826888267808878867888382688813768826888762488828862584888258883878288013276886887882670880848878088768868832882678888137688268887624888248882640881088848868837882786888051327688688788267088088780886788838268881327688618887882760880986081488808876886883288267888851376886288876258882886258188825888382688813726888260888872610888488688261048848848810888618883788278688788054138288813828884138278888132882688884513878881378827888388513826888388137882786887883882405163828896891637982798893885137886788938813788678893868905163828896891632882798893868951638788938813678896788938689450188138880168981388805188168985168981386888376245885884588588425888258858862540980984098098548848825488488548848867245098091890951891894509809850980982094518913889518913889094588588724509809809588458809588209458858189094588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414592.mids PN4.CrossLeaf.Archive.CrossStrict2414592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414592.numeric) 251 5) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2414848.mids PN4.CrossLeaf.Archive.CrossStrict2414848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2414848.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2415104.mids PN4.CrossLeaf.Archive.CrossStrict2415104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2415104.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2415360.mids PN4.CrossLeaf.Archive.CrossStrict2415360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2415360.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2415616.mids PN4.CrossLeaf.Archive.CrossStrict2415616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2415616.numeric) 0 76)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 554 133)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5167
namespace PN4.BankArchive.Chunk5168
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5735342; DFS class starts [2415692, 422575, 29438]; lengths [751, 124, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(-4096,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442541554447837616174791958816038306940006187008
private noncomputable def shape : Shape := (BankGlue.unpackShape 1749 0x513674520880882018818801881882058188581880518818851881885204884884088088420138881880188188021881882188188742909598290959198205488418818854884880458851881884588518818867540288288028828188420138881388388018813888021798818821388818850421888288241888481882401368865888388136886883880138688388138688388041388818841388813888795042882882488488204188188416898188401888018818836745098288509288092884528828852882098874592882959845288288209858867420958809588092588588254098098409189091894095880958874290985929098542882882409809848813764205138881388851388813888501881880188188502138881388821881388820138881388801881884509218818820918809850921881880921888620451387888138278888513888138278888451387888138788851388813878884501881880138881388850188188013888138880254188188413888138885418818841881885421881882188188241388818841888672540137987926898387981379879688388017938838813879838840179328826898387981379879268883879801793828838798137987968838854013888138798801798813888401793888138788801793888138882504132678887882678588788678883826888136288862788828838268884136788788672588825888728828838628881367888678588788386880413276886887882670880818878088678878832882678888132678886882678088788688328826888413768862888672088821408888827088488788328826788868813678878867288248887828838678880451382888132882688838851388813288288388451386288838813288267888688388513868838813862888388724095163989813979938809516898138884509188091798850918809188250416382889689163889841638788938816388984016382798893881368962788893880163889388163889388054188188416898168985418818841388816888367452882885209809820988245098098509809845885098874528828852882885428828824884886724095189189509189091894095885098098240951891388909518913889094588518918972409588509809840958850980982094588588094588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2415616.mids PN4.CrossLeaf.Archive.CrossStrict2415616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2415616.numeric) 76 180) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2415872.mids PN4.CrossLeaf.Archive.CrossStrict2415872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2415872.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2416128.mids PN4.CrossLeaf.Archive.CrossStrict2416128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2416128.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2416384.mids PN4.CrossLeaf.Archive.CrossStrict2416384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2416384.numeric) 0 59))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 687 124)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5168
namespace PN4.BankArchive.Chunk5169
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5737093; DFS class starts [2416443, 422699, 29438]; lengths [811, 116, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797351196308318081275618163475073873330675264802816
private noncomputable def shape : Shape := (BankGlue.unpackShape 1853 0x53176029458858845882980294884829860295488439839829485880295488488294887605298298548848804884886054298829852984880429829858817605423883882388388423879838791882387983879188452882838825885838805942938895942982986052438188381884381883818842317888710888168868831788817688688788231788817688688786883178881678878868854238838823883882438788387884387818838178880524388388418818842381798838168982381689838168985248848824388388438788388670254884388388458388583882458858845885880254381883884381688838188543888438188381882458388588548843883887059294885298294880524884882438838843888254884885488488317064529829829588452982982958864588295884298298062945398391885391883918829453983985839862945885882945885887605488488588054884884886052948842982985488488054884885488488176042538790188837987901888537987910888379879108882537987901888379879016898853188791688831798879106898088452388388238838798253883885387983878804295387983879189529387982938791894295838829583886045231078888170688806288868807868878831780888176048880880658488588688768860888231078688808810762888628488288786880768868878831708806888788170648848868806428838288483886887068880688825310788881706288880628588588688076886887883107868880881076288862838488288768868807688638887885317808881760588808860583888058887688608883170880688878817063848838868806348824884883828863888706888603888088245387808838078188853878188380178887884538178088831881780887885318817808878831881708806888788052431881796896893188167989689431881678896893188167889689423108881607988960889317888167808896788923108881607988960889316898167889689245387983879853879838798453878838178885381883817888760245387983818853818838188453883818853818838188452882885288288029458388583884295882958860254381788838168884381078888381078888453817888381788853816888381788852438838843883884238838823883818802453818838188538188381885438838843818838188254884884588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2416384.mids PN4.CrossLeaf.Archive.CrossStrict2416384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2416384.numeric) 59 197) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2416640.mids PN4.CrossLeaf.Archive.CrossStrict2416640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2416640.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2416896.mids PN4.CrossLeaf.Archive.CrossStrict2416896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2416896.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417152.mids PN4.CrossLeaf.Archive.CrossStrict2417152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417152.numeric) 0 102))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 811 116)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5169
namespace PN4.BankArchive.Chunk5170
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5738946; DFS class starts [2417254, 422815, 29438]; lengths [772, 32, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(-8192,-4096),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797351196308318081275623115310788878577689184718848
private noncomputable def shape : Shape := (BankGlue.unpackShape 1607 0x53176402588588288025885885828804258885298288458858860425838858852882884258858852882880452882885288288458288528828876402882880288288402888028886025884884288288024884884288288176402538838791885813888258387985838805238818823817988138798852388388238798387918804259798581885921881884528828852982798865402381881388823818838802188188238188138880243178881786887883188167888841387888138688842381788838178882381688838168885024188841888428828802413888138884178881884238188178882138881388867420588588058882058858805885882054884188845885884058858805885887420588808820598808825088048848840880883170642588588528828842588588528828846588288652882885886042538838188518818825388381885188188452882885288288045238882388852882388845288288528828874602888028886058858805882886402882880288588402882880588588176402531887818831887816888513888138788825387883878853878838788025318817968883178881786887885318817888138798388253879188387818853817888381788840257938879388518818825798388588025387983879951798817988253883885798387986024531788817648886208882887883178088817648848862088488208887828853178688817608886028880887868831708868881760288808860238883882088876886884513878288388137887688268883885137887688688388137887688628883884253188178088788318817088068887885381784888318817848882531881768868878831881708806888788531881768868883188176886888024513867888388137887868938788513867889388138678893884513878881387888513868981386898425381788838178885138788838178882538168883816888513868983816888764205885880588588205388388588058858824058858805885884088058858862405388381885388388051883818853883884058858850880882405885880588588405885880588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417152.mids PN4.CrossLeaf.Archive.CrossStrict2417152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417152.numeric) 102 154) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417408.mids PN4.CrossLeaf.Archive.CrossStrict2417408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417408.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417664.mids PN4.CrossLeaf.Archive.CrossStrict2417664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417664.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417920.mids PN4.CrossLeaf.Archive.CrossStrict2417920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417920.numeric) 0 106))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 927 32)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5170
namespace PN4.BankArchive.Chunk5171
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5740554; DFS class starts [2418026, 422847, 29438]; lengths [448, 41, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(-5120,0),(-4096,0),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142938980874006708100777224312732251777365746949050368
private noncomputable def shape : Shape := (BankGlue.unpackShape 977 0x23176029458858829488092948860294583985839829458858802954884882948588670429829842982984029858829088704894884029880298298167052488488243879838843879188386882548848854884388388502438838843888243888438880243188178688788318878188431788816788868831881688824387883878843817888381887950248848842882880423868938188238818824388843888670524884884238882882458858845885885402882880288288024381883884388388428823888709594885204884884880248848824884881367042588583882588538838842588588258858840258388588258858802581885818825885887024598945985984285882858802458858845885884258858825885886705423881882818842381798813888238188138884523883868823879838179882583885688386885402188188238818820880188188024138688388138838841388813888423816888381688823818813888705942918829859428689288504288288428828802418818841888241888418883674058858850288288028884508808850880887402888028828840288802882886740258858825885880258858852882884250880885088088250880188850880887405928858288059298588542882882048848804888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2417920.mids PN4.CrossLeaf.Archive.CrossStrict2417920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2417920.numeric) 106 150) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2418176.mids PN4.CrossLeaf.Archive.CrossStrict2418176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2418176.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2418432.mids PN4.CrossLeaf.Archive.CrossStrict2418432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2418432.numeric) 0 42)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 959 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5171
namespace PN4.BankArchive.Chunk5172
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5741531; DFS class starts [2418474, 422888, 29438]; lengths [914, 81, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(-5120,0),(-4096,0),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783753248061826190578467866689153423091725647237120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1989 0x231760429583982958398429588295880294588588429829860294539188391885391883918829458858398029458398583982945885887604588588458858804588298482986045298298529829845885884058829802982981760524379879108883798791884318879168883188791882437987901689883798791088843188791088831881798824538838853883884538798387885388387880529438689388294386893868929548843888605243178088788170688806588588688708806888317888176886088878688431786888176088860588808867887883178881678088788678882431078688808810762888628388288786880768868878831078880881607828887808870886884317088088788176038880886038428888048887688608883178688817608886048880886788788245387818831880178887885387818831881088088453188178688788318817088088788531881788831881786888054231886179889318816788982318861889386188942316898610798889318816788968923689618893188618892453879838689538838854381883884381883868867024538838188538838188453883818853883884528828825885880245381688838106888853816888381688845381688838168885381883816888452388388238838825388388538838870529488294884529829852982980254388388438188388543888438838845288288528828831760452838823888528388288452882885288288045288288528828845288288528828860452388188238188188521881882381881884528828852882388804528821888528828845288288528828876450880885088088405885880588588645088088502888208884508808850882881670254318817988381798843188179688788318817888541387983883188188413878838813888452387983817988238781883817888523818838188238188381880254316888167088580887886883168881678878868843178688817608886028882886788831788816784887886885413867888388138688388413788678878838813867888388245318817688688831881768868878853188168883188178688845318816788883188176886888538168883188168887042513888381885188138982518838851881884523883868923883885288288025413868981689841386788838813868884516898138885188138885243818818841388818824381688838188413888188674205388388588508808850238882882038880882405188381885388388051881388853883884508808850188801888720458858845885884058858805885882045885884588588405885880588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2418432.mids PN4.CrossLeaf.Archive.CrossStrict2418432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2418432.numeric) 42 214) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2418688.mids PN4.CrossLeaf.Archive.CrossStrict2418688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2418688.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2418944.mids PN4.CrossLeaf.Archive.CrossStrict2418944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2418944.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419200.mids PN4.CrossLeaf.Archive.CrossStrict2419200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419200.numeric) 0 188))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1000 81)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5172
namespace PN4.BankArchive.Chunk5173
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5743525; DFS class starts [2419388, 422969, 29438]; lengths [692, 236, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(-8192,-4096),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700159861938061567208378894936217130051543775592448
private noncomputable def shape : Shape := (BankGlue.unpackShape 1855 0x1367029541881884139698813988295488418818809295948970295413968839813968884139678872980883968813967887588839688542913988291882941396883981396888054291398829188294139769893981397898529488294139881887620541369789695883698698136986983869841369758298969758298936978869729891369758098969758298936978869758298954318817896983818843169788698169708896978931698816970889697895041693886981388843818838188041693288278986938816932882789838698413698697883869831698816978869850241357887688688576888768288688376886886587885878831587688878815788768868858768884163883588588368868813688586883882431788788175868858876888317888158788788431688817887883188178880241367508802982980958875088029829850880298867520888204888088529829098752088088204188581884880488488502888024888288367298098758298098672580985882987528820980985288209883176508802982985088029488488658098508802988765829858098658858098157608802884886098088760248848824884880245838858388488248848860929802488488248887652882098852882094880986582985288209809841367288288725808882588862758887887258088588258088836288278886278882788813672588828875820888582886758288258885788724888208883687886278882788824317068588806888768868817605828885088028886058880588876058880582888608805888317680886887688817658048885804888658088580887658088580288868588413678870888675828828875820888580883687886788728883167887588868817658288580288865885808876858868869052431709897891758698976989317898178978941769893881738893882413769098976950980989376889769582989317695809897688917569869098976958298941736986928893789768891736986958893789768895243789718893878943188789381882431789871690886989317898716986989413789768893878931789817688978936729095880929598709294588588092945888672095438189388438169893816989095488418938829095948972095431891788938189431788917680986889318917685886889540913889093880941386889381788920954381893884381789938189095488413889189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419200.mids PN4.CrossLeaf.Archive.CrossStrict2419200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419200.numeric) 188 68) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419456.mids PN4.CrossLeaf.Archive.CrossStrict2419456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419456.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419712.mids PN4.CrossLeaf.Archive.CrossStrict2419712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419712.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419968.mids PN4.CrossLeaf.Archive.CrossStrict2419968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419968.numeric) 0 112))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1081 236)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5173
namespace PN4.BankArchive.Chunk5174
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5745380; DFS class starts [2420080, 423205, 29438]; lengths [392, 100, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(-4096,0),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700251207184191323548930571584244289780794865500160
private noncomputable def shape : Shape := (BankGlue.unpackShape 983 0x13670529488294139881885298294889750294139888294880294139687883981396888294139688813988052948829413988188529488294188188675024318818838841881882438884388802413695878969587098936986958789316988169587896984136986958838813869838824318869178983869188431881698838188975024315868881586885878831881884138588388138882431885818838843818838820413567887886708809870488808856788748886702884880987402882880880288488367887588856788788672882987248882881356886788788568788670888742888288368588568867887884316788788688165878857887088867887588831688688158687886858804136788758288588576888672888724888288368867887588813687885788768883878843168788788176588582886858876888316888176888788520431881883884388804188843888204317586989789175869098975869891358789587698938587894317898716988931881789789041376989758698938789138789388431881768898318818836729409858897294095885809829094886725094880943818938850948840938809897520943888094882094318917688893189168894093817889093818925094880943818938189509488094388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2419968.mids PN4.CrossLeaf.Archive.CrossStrict2419968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2419968.numeric) 112 144) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420224.mids PN4.CrossLeaf.Archive.CrossStrict2420224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420224.numeric) 0 248))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1317 100)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5174
namespace PN4.BankArchive.Chunk5175
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5746366; DFS class starts [2420472, 423305, 29438]; lengths [88, 86, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(-8192,-4096),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905544932235993166364729664599734389017130979291054080
private noncomputable def shape : Shape := (BankGlue.unpackShape 347 0x67029541396929881396929884139692983981396929839829451398813969885139881396988092945188188518818870294513967298298729829839688139672982987291882983929851396729829872982983968813962978872982983929829451396088078883981396088078883968851396788788398139608807888396880295413976989398139769893984139769298939813972989398294513978981397898513978981397898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420224.mids PN4.CrossLeaf.Archive.CrossStrict2420224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420224.numeric) 248 8) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420480.mids PN4.CrossLeaf.Archive.CrossStrict2420480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420480.numeric) 0 80))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1417 86)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5175
namespace PN4.BankArchive.Chunk5176
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5746714; DFS class starts [2420560, 423391, 29438]; lengths [179, 172, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-8192,-4096),(12288,16384),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592724554751567976494237105705713496765297179680161952230817792
private noncomputable def shape : Shape := (BankGlue.unpackShape 701 0x72054136970929896972950980948893697298298697295809891693709582989752909829094889369729829869729580989416937092948897294095890969589936972982986972940980989169370929395899729095694899936972980986972909158999543169078886978816970529829889697029889316907888697886917058488588970588894316907888690881690742982989748896970298893169078886908869107429969588972989072989789054169327098982758488978936986927888169327588982758098978936986927888416937209889724098098488936928869278881693270989789275098098971989369288692788854136978869720888288386978813697886972088828836986978841369708886972048880882088836986972888136970888697205898088208883698697288829094513876989388173869893878951387698938813789769299938789)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420480.mids PN4.CrossLeaf.Archive.CrossStrict2420480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420480.numeric) 80 176) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420736.mids PN4.CrossLeaf.Archive.CrossStrict2420736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420736.numeric) 0 3))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1503 172)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5176
namespace PN4.BankArchive.Chunk5177
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5747420; DFS class starts [2420739, 423563, 29438]; lengths [457, 107, 1]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-8192,-6144),(12288,14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194016407029556548010813070364727571960576335234673728831488
private noncomputable def shape : Shape := (BankGlue.unpackShape 1129 0x1367029548848188295848809529829870295418813988413968881396829885294882943983918802954884188139885298429829867205416988169388698416938789386981693758897582989369869729895438838698431886918831698869107898088504188188481880416938881693828869388416888168387883882950948809481887520413586885868838688135868788586788788358688586878843818831881580885880413888135885828838841388813858838820413674888748588488674858848588748582884858836878867488874828848813675088029885809875029880294884839850880298867520888204869848848088529829488752048884884201888088201a38838801881885028884208880278982883675888758298580986752882480988582987520988240980984885288209884310688881068788788680883107688878806888107658488584886858876888067887588876888401368288268788688382688813688687883868801362788827588882675888758488588687883268882687886881367887886728887582088858288368867887880254718897318818894713869838897136909869580983688695889541881789841738898173826988973889524388388483882438718893718897108889417888173868883883672909809870929189092986720954884388381895098094882950980987209543883818943816889381687889509488094189138892095488438838189509809488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420736.mids PN4.CrossLeaf.Archive.CrossStrict2420736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420736.numeric) 3 253) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420992.mids PN4.CrossLeaf.Archive.CrossStrict2420992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420992.numeric) 0 204))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1675 107)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 766 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5177
namespace PN4.BankArchive.Chunk5178
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5748549; DFS class starts [2421196, 423670, 29439]; lengths [721, 216, 19]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-6144,-4096),(12288,14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194016407029602220633877948535003410284589915099299273785344
private noncomputable def shape : Shape := (BankGlue.unpackShape 1911 0x136705294882914398398398529829391488809529829870529413988139882913946829862982983948852939488392914088088488052948829143983983985298293914888675204691388388693188188438698386980416988169884188388204691375809897582989378875829896913578970989570989729098935885789729894316988691078980883691886910588808804169328825888693881693288258886938841683878838816838588388509294880929413888138887502431587688858688157887680886885868788315876888587885188167887088876888415836882883881583688268883882431588851881078887883188581088843188158788831881587888024137650880298392985029880291394888392986580985088029398398576208808802584888288609802882886720469a69a348848804188188486880929488702a41a8a2348a4aa413888381880247a97a94188188238488483883675829858875809858098675288209189109895829875209882093814889109895288209388109893156708887029880886702918839488098702914888394298802939839298657887298875829858098156702884880987024884884288802884886702469a69a41888423886882880929488702a4a1a842a38188238a381880247a97a94188824388843888567288872098828867209488148892987209148891409889209189109894132675888758108885886878826578871488885788714088088488148886588758883268882678875888688132658788578871088886878825678878867488874108881884188865878858788326888265887588868824310768588688788078881075688638288348842882885868388768588688076588583828868588768883106588758886880788810567887886748887438288388488658788587880658788758382885886878841367887088867582088858875802188885802888368867887288813678875888657887208888578872048888028883688678875888502431887188931887188941789817898243878938789438838802473169580986881695809869582989317569869098976889715698690929856986929894173698269889387891732698825869889387892437188971069880889317898710588808894317888716888813876888387883672958098092987290958809582986725094880931894189189509810938892950980987250943818938189093148891476880987688098950914889109348842882889250948809318914889509189091384889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2420992.mids PN4.CrossLeaf.Archive.CrossStrict2420992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2420992.numeric) 204 52) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2421248.mids PN4.CrossLeaf.Archive.CrossStrict2421248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2421248.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2421504.mids PN4.CrossLeaf.Archive.CrossStrict2421504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2421504.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2421760.mids PN4.CrossLeaf.Archive.CrossStrict2421760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2421760.numeric) 0 157))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1782 216)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 767 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5178
namespace PN4.BankArchive.Chunk5179
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5750461; DFS class starts [2421917, 423886, 29458]; lengths [533, 266, 22]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(-8192,-6144),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569451942735038372115265349348939027158097663077924864
private noncomputable def shape : Shape := (BankGlue.unpackShape 1641 0x1376029415898139569893984293958939291589802941539788958913956298298939589439295188939291506888958960942982939802945188915398958942958939291589876204516937897482989369869789951693709488974298295869893697298869729488994531886918893516908889569107488980789894051693886989513868838890516932789827488986938288951368868728883868894025137648088480298864884808874682886208808820589805898468862982088088376848868876482884820988648848288951327688878827684886887883288278889253106888088107684886887880768886889513687887684886883876888902513760429829583984398392980429395882953918839a43929839529829860948392980429829158884398395829876420569869a588058858820569aa5386983698a501698818801a698168388842051a388a538838a051881a8518818820a5aa50a138a388a642909829095818842057897a958805885882057a9a53878938a05178981a8571888713888836709398098709392980939876240980915889418915809892409158890915388a941098915098098962948109892409809158894189109899153267481088848874088108884818876886882764588518810888458188510888102883882088864858845885188178887648848158886848895326878882761894818968876888923510763983948868876888068788895107645885388382884538838853828831882088188648588458853883878876488483858868488076483828843883828864884838876886889513670888702888088672048588808820888702485838848824888204888088368788672888720888288962940951889095173888892045713698694883869899571369098694098097298936886929899453789718899537188971069880698899405173889789951738888905173269882694888973828899517386808883878893760929809291398960929809298762094385893189156989940915899109385899209431589951688993158991509788994109538899109358952688899629409809189209453889318915899410958991095899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2421760.mids PN4.CrossLeaf.Archive.CrossStrict2421760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2421760.numeric) 157 99) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422016.mids PN4.CrossLeaf.Archive.CrossStrict2422016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422016.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422272.mids PN4.CrossLeaf.Archive.CrossStrict2422272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422272.numeric) 0 178)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00206.records PN4.Certificate.Domain.DomainBlock00206.all_ok 1998 50) (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 0 216))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 786 22)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5179
namespace PN4.BankArchive.Chunk5180
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5752104; DFS class starts [2422450, 424152, 29480]; lengths [61, 35, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-2560,-1280),(-6144,-4096),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569451988407661430347295646262683675858639017031516160
private noncomputable def shape : Shape := (BankGlue.unpackShape 191 0x67029139546986984698698395488488392915488488588092939518818870291395429688296884297688829688395429829842982983929154068880688840688806888458858802913945789729895789789394588588392914588588488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422272.mids PN4.CrossLeaf.Archive.CrossStrict2422272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422272.numeric) 178 61)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 216 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5180
namespace PN4.BankArchive.Chunk5181
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5752296; DFS class starts [2422511, 424187, 29480]; lengths [165, 143, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(-6144,-4096),(14336,16384),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462845245492463510536783400017787562345465071190154503501398016
private noncomputable def shape : Shape := (BankGlue.unpackShape 615 0x720546913709395889729569098690948893729829872915889969137095839897529690980969294889372982987295818994691370939298972969094589993729829872916909899691370939692999709692949399937098098729169099995431690788869869107586939997890729898369107888869107586948897890758898341690788869869107888846910769389978907389986910769389978907389980514693275889827586989789693275889827586919897894693827888693827888146932719898276949997896932719898276919897894369869278983698692788854163883788720888288386828816388308872088808838682884136807888687208882883868278881639830887028880893869288092954176838883881683883884173888388169388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422272.mids PN4.CrossLeaf.Archive.CrossStrict2422272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422272.numeric) 239 17) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422528.mids PN4.CrossLeaf.Archive.CrossStrict2422528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422528.numeric) 0 148))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 251 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5181
namespace PN4.BankArchive.Chunk5182
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5752914; DFS class starts [2422676, 424330, 29480]; lengths [259, 279, 123]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(-1280,0),(-6144,-4096),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908938816520271929681012301160032308916866124890112
private noncomputable def shape : Shape := (BankGlue.unpackShape 1321 0x5413670295139488813948a3983952918829148880939529829870295139a39488a3952914888291a4880295391488813948a394883952918829148886720a54369aaaa5041a698a4168388388168a3880a41a38aa0952941881882941788817a83887a02a541a789aa5243789aa4738188831887a82a47a188a36729139098909398709391298909391298967209513848891348848a915093880938488929150980989720953148891a9a150938488093488a9209538148893189148a91509388093848891367029513948881394a839853929188392914888095392983929870295139a39488a3952914888291a488029513948881394aa394885392918839291488867502a4a1a69824a3698a461881aa68138880a2a4a6388a50929438838809294168a38868381887a502a4a1a38824a3789a431887a81738883880a2a4a1a38a3672913958892910989729139580989291390989672509138488909134884a895109388910938488929510989109897209513488a9a150938488093488a9209513848891384aa9150938809384889413760291394aa3948a3929145895894880a392914aa4589a60939429829188029145a939a3948a394295892915898762a0a45a95a9a629409517a88909517a838892a40a5a90a5a937609391298910939298962913989291390989762093148a914aa91093488458958992a145a9a9629140980938892091438aa914509895093889913670291394aa395893929145895895890939291589870a391a295a90291395a9395893929154889589670a2a45a95a9092941568a938589531886878997a2a0a51a3488a93670939129890939189710939298910939298967209314a8914aa910935895488992910938589972a10935a95a99209135895a991093589548899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422528.mids PN4.CrossLeaf.Archive.CrossStrict2422528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422528.numeric) 148 108) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422784.mids PN4.CrossLeaf.Archive.CrossStrict2422784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422784.numeric) 0 151))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 394 279)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 808 123)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5182
namespace PN4.BankArchive.Chunk5183
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5754235; DFS class starts [2422935, 424609, 29603]; lengths [481, 90, 35]. -/
def input : Box := [(0,1024),(0,1280),(1024,2048),(-1280,0),(-6144,-4096),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908938816520271929681013539118961060228619604869120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1211 0x154326715088088385881580988715038838830880488488385808810588385883858867887158888267514688680884881468088680a3884688688514888418810988751402a8382880a382a8408838288140a3288a2a0a3884208388832a82a851408808848841708888170a388820888675814888588715088028848858288158488832675108881380888581098871503883883088048848853883808851088810888678871588882675146808868848814680a3886808846886885148881409809848875410a382a83820888102a8388388142a0a3882a08388432a82a8238a85410888108881470a388870888420888288675188108885887514888102884880885188108884327613088048848838088130589589450889058958938508896148098813088458958938589761881385898681882764516820888288915682a8952388891452a0838895a9452a8952a388964518891578895894517088878891572a8895728889761458908824888145088902589858924858986148881458958948832671308805895893808810988713058980548895488938058981308805895893808867887138888276145682a8960985208889543886889154a2a0a3889542a3882a8961547698909895488915472a887208888954238882889761028828828810258982548898082886109881028858928854326788788826715889189715388384889158896788788326788718988267158891897154883848891588967887189843276818968878827615899154889961488914858997681896883267887189882761382889135892548890989618913858997688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2422784.mids PN4.CrossLeaf.Archive.CrossStrict2422784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2422784.numeric) 151 105) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2423040.mids PN4.CrossLeaf.Archive.CrossStrict2423040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2423040.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2423296.mids PN4.CrossLeaf.Archive.CrossStrict2423296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2423296.numeric) 0 120)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00207.records PN4.Certificate.Domain.DomainBlock00207.all_ok 673 90)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block28 PN4.Local.CapBoxData.ok28 931 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5183
