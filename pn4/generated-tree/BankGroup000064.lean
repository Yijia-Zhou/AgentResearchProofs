import CrossFrames0919552
import CrossFrames0921600
import CrossFrames0923648
import CrossFrames0925696
import CrossFrames0927744
import CrossFrames0929792
import DomainBlock00091
import DomainBlock00092
import DomainBlock00093
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData011
namespace PN4.BankArchive.Chunk2048
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2239414; DFS class starts [919947, 188172, 11597]; lengths [514, 47, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(-2560,0),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255730232290680466350435278216371338502144
private noncomputable def shape : Shape := (BankGlue.unpackShape 1121 0x20453618788188178876886881367888768883670888788760848808862888536187881881678886708588088708881360878808860872888087883670829808298708808867028824858848808248887082588808298453671488485881829871881887164828828864858288248881688648288298361748298488742982908848298178874829829817648208882488864828829876428820858188085884288208588864820888298536170858829875088082985829871858298182981670588582882588870828829867508288028824818848825808488580887528820848808829836170298294858829088702948588294588586398829048848588170298298298729084882948816702485884882458858183884588588204884588588084887204884588588084882908867024581885188183808845885818824518387881388364888486788851388368867887881368867888367082980887886708288082887082882984518818768885186788816886723888878820458858188457897188957183889718382989408588085887204588583884538838689538689638182989048588458858689294858940567188838816788876388868857631881883886388876138832884828838188621888388056718388388387886713883288082881828831881878856731828812882580888328821888738182883886731208882408808588488120848882048845885878848823184881848838837182882887120888248088821888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0919808.mids PN4.CrossLeaf.Archive.CrossStrict0919808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0919808.numeric) 139 117) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920064.mids PN4.CrossLeaf.Archive.CrossStrict0920064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920064.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920320.mids PN4.CrossLeaf.Archive.CrossStrict0920320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920320.numeric) 0 141)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00091.records PN4.Certificate.Domain.DomainBlock00091.all_ok 1804 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2048
namespace PN4.BankArchive.Chunk2049
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2240537; DFS class starts [920461, 188219, 11597]; lengths [152, 44, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(-2560,0),(-4096,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219859481860363871202750894854229435117534732288
private noncomputable def shape : Shape := (BankGlue.unpackShape 391 0x0436718918918976109891891688936175809858891788967109582889158098917580985889436751884188129829829188758188298764158858851881208882098854828841882188188614828825848882918836751088298102982948829094885298291887518812982985829867512088088209488098120483884583885836886880488486882094583868858368867888094788758885210880981882104884878909487891088098751288288120488483880848820948388094882958188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920320.mids PN4.CrossLeaf.Archive.CrossStrict0920320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920320.numeric) 141 115) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920576.mids PN4.CrossLeaf.Archive.CrossStrict0920576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920576.numeric) 0 37))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00091.records PN4.Certificate.Domain.DomainBlock00091.all_ok 1851 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2049
namespace PN4.BankArchive.Chunk2050
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2240929; DFS class starts [920613, 188263, 11597]; lengths [111, 34, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(-2560,0),(-4096,-2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445560374583252818055630662722282668453742635933696
private noncomputable def shape : Shape := (BankGlue.unpackShape 289 0x0361709488488917889176480928848092882486896889367412982981290858829509809841298298291858871482984829829188764120888209588098120584818854838848368818788058858488209548387884388367888768880957884876888142882058858388088425888250980938689580982416896098961058858809587488996418810880981488488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920576.mids PN4.CrossLeaf.Archive.CrossStrict0920576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920576.numeric) 37 111)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00091.records PN4.Certificate.Domain.DomainBlock00091.all_ok 1895 34)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2050
namespace PN4.BankArchive.Chunk2051
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2241218; DFS class starts [920724, 188297, 11597]; lengths [688, 303, 19]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(-2560,0),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206317696225906501046296248318368180887552
private noncomputable def shape : Shape := (BankGlue.unpackShape 2019 0x036170929485880929488917092982989167092548848189458858809245885884887092548848848588290989367129045885839688453983968853967888639729883982954093968809396788840939678880963972982983929829145808850880878954809840980978971295088480882954884809829158858489671204513883809813808688368809486885361888108809658881360888086788836097298809809672882887288845361788758881881768848876485884884868836148788478870829829814884878814768886708288878847628882886702882588820888720888298536158788578870829829815885878816578870828828858788657088870288248882088857887082882983617029829488290887029488294588583982908488170829829870298298298167024888245885818848588208485880848870288248588488298670245885808a4858824518388aa45818288518688a20485884587895718897a9084858870258488488245868956896a9458858829084880457887186888567188838876182098838821888457621888388268887621848388188382882618888567321888218882388838728887621380883084880848588138838832188821808488826138838838868820954365788478870982985848788675488480928848582885788748288298365709887092918929098578872982985670921898209887288298670921485838891488920914889091897209148890918929843647298298710929892918947887291892984762189189218982618996887620915848388909158892109588910989260915889960918918936709291548398439839a92909158488972910958892910989670921a914527688882a78852a7a8a9209145728897a957a9a909145885878997209154638896a946a9a909154868846886a9929109584899409576238488838826888762438831891894838838248882648388885097623580985809189388382588826583888809762310948588909145885827888931890918932189821094889189263189091893818963888210457897188957183889713883829894572399897213993991848895736188829689972399618388389950947239968897239965888940972399648889097239963189097189938991405885878805885788726888945098097885097880972638888971205438838689438689368961809895438618893689618582989436896184829893618298961297892970889940588586388850863888068963827888925094368965829893658896578929789940936482989642982978990963297882971095899995409688096388840963828880963827189889291548848954809840989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920576.mids PN4.CrossLeaf.Archive.CrossStrict0920576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920576.numeric) 148 108) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0920832.mids PN4.CrossLeaf.Archive.CrossStrict0920832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0920832.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921088.mids PN4.CrossLeaf.Archive.CrossStrict0921088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921088.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921344.mids PN4.CrossLeaf.Archive.CrossStrict0921344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921344.numeric) 0 68))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00091.records PN4.Certificate.Domain.DomainBlock00091.all_ok 1929 119) (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 0 184))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block11 PN4.Local.CapBoxData.ok11 333 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2051
namespace PN4.BankArchive.Chunk2052
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2243237; DFS class starts [921412, 188600, 11616]; lengths [207, 28, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(2048,4096),(-2560,0),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255730232290680466388214930666263995768832
private noncomputable def shape : Shape := (BankGlue.unpackShape 469 0x4507631891893883688688763248882184888382188862388838807613828893189189236881896887632481858848824188108809588481883218882184888623488488838288507631891288938189638838876325818488588251881084884885818832882581888623588581883883828807631209488891209488893189120988962318918938838218987632140858850880884580985098096881488485882140588587880588578876288884509809728885097288809726388888148588458858832148848818821408858088458858098188623148848814858848588381883218882184888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921344.mids PN4.CrossLeaf.Archive.CrossStrict0921344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921344.numeric) 68 188) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921600.mids PN4.CrossLeaf.Archive.CrossStrict0921600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921600.numeric) 0 19))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 184 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2052
namespace PN4.BankArchive.Chunk2053
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2243706; DFS class starts [921619, 188628, 11616]; lengths [116, 90, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(-2560,0),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774953537945384319313268770562247820861440
private noncomputable def shape : Shape := (BankGlue.unpackShape 411 0x120543818689386188943689186298936188916088967088994536788967188993618298961298298953678896718298993617882989612978929708489994053883885386893867889503883867889038618893678896721888892540368961899367889672989903618996178999367588298967518829188994036189961298993629788962971889903617889961729899936297188896297150889548999945038689386788903689678893689672888950386788936896728889036788967218988936788967218882889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921600.mids PN4.CrossLeaf.Archive.CrossStrict0921600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921600.numeric) 19 116)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 212 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2053
namespace PN4.BankArchive.Chunk2054
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2244117; DFS class starts [921735, 188718, 11616]; lengths [105, 90, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(-2560,0),(-4096,0),(-4096,0),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357856766682657392119769100830189704251798676809424088096768
private noncomputable def shape : Shape := (BankGlue.unpackShape 389 0x61245073889736881829890713883889736182982981298298950367898718689973618298298612982989907136882983629882989736129829829829618489994508789087238889507897688907268889726388889254073688189973629882968990736582988296899736298298296588994073168892918997362982982964889907362918929829168999736291489589291882961489489994507897288907288972388895072889726888907238889726388388891929509487894097899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921600.mids PN4.CrossLeaf.Archive.CrossStrict0921600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921600.numeric) 135 105)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 302 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2054
namespace PN4.BankArchive.Chunk2055
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2244507; DFS class starts [921840, 188808, 11616]; lengths [120, 90, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-5120,-2560),(-4096,0),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911165666057270373174649766480477299245999970086912
private noncomputable def shape : Shape := (BankGlue.unpackShape 419 0x67129450639788863978839806397488839863974888398506397298839788639729829839788063972918829839729886397294882983972988294506397298839839671898806397298839788639748298839788506397298298397886397129891893978806397291882983972988639729189298397298812945087880789768895076889768890673989876398892945078878807688976889507688976889076398897639889712940588588508689068963989294058858850839806398963989129458088508892954808840889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921600.mids PN4.CrossLeaf.Archive.CrossStrict0921600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921600.numeric) 240 16) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921856.mids PN4.CrossLeaf.Archive.CrossStrict0921856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921856.numeric) 0 104))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 392 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2055
namespace PN4.BankArchive.Chunk2056
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2244931; DFS class starts [921960, 188898, 11616]; lengths [179, 36, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329563641574484125319334323611457560801280
private noncomputable def shape : Shape := (BankGlue.unpackShape 429 0x507364188129858298481886418288128858288418812882883648182982986428818288298736429858298481886425888528821881884288258188863482984288258883482982980367418298129829588429812982987418812982982987641288258881250880885882504884880481838848387885088088418288125888250880885886421888125888250880885882948188367429812982908942982918847887298298764218089188125088088588205488483889058894218882108805889180896421888215885808918588429829188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0921856.mids PN4.CrossLeaf.Archive.CrossStrict0921856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0921856.numeric) 104 152) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922112.mids PN4.CrossLeaf.Archive.CrossStrict0922112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922112.numeric) 0 27))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 482 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2056
namespace PN4.BankArchive.Chunk2057
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2245361; DFS class starts [922139, 188934, 11616]; lengths [141, 30, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178758651325284724067844704868443604676608
private noncomputable def shape : Shape := (BankGlue.unpackShape 341 0x03671529829488529829480881298295887129858298291887615248882408808848088524884882401885878801858388581838840880788788125848088584882548840880868958480886125848858825488408808858488291858873651298298129488294808951829829188651288208948812408808848824058890587889408908952184881882148840890891488488365298291882958862518814884808958184882958188)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922112.mids PN4.CrossLeaf.Archive.CrossStrict0922112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922112.numeric) 27 141)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 518 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2057
namespace PN4.BankArchive.Chunk2058
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2245702; DFS class starts [922280, 188964, 11616]; lengths [714, 158, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206317696225906501046295527731432953769984
private noncomputable def shape : Shape := (BankGlue.unpackShape 1743 0x036712945808850880868829450880688396885063988639880639718888639729888129458858088294580885088088712948588294588586892914884858976124501881878801838818387885018388183878801388368876888138836887688688450880878850878801878818768882450138788367888768848817388873688486886488801364888487688836487884884768887628886883614884878848188148768884768887628828826898501368876888367582985887887658288582886582888136788876885883675885887887658288582882586898013672982987887620888288628829836729084882948872982986720485884588588408808588240885808848872048848588485882981367298298788762488828862882983672948588294887298298762458188518818088458858188245885884858826458858896488845076888768880761828828826888762481888288268885076182883882688876218882882688807612882384883883818288261838818868876123888238488388238188826183883886881245088086895086890618896388945808850880882450638896388906381848896384818895063818789963818789906318298129829789963182981298297899450880688688506886880638288962388896124508808789508807188971828894588580882450718897288907182488897248183998950718239989721839989071239982399688971239982399688945088088508807288972889291485894588589367129405888508808829405839890563988639788892914588588458850890897291485884089588294188188761245018880183883885018388189013883688768881894508807888508807188878824057368848188486883648187884818846788817886728887889051368875888367588858875862888582883617298870298929817887298298176208882886288876204858890488920488908962048895882989450768889076248888288950762188828828890762183808918823888261888891240588588508806388984580885808824056388963848899056381878996318812982989940588950688906238889962145088088508807188984507288990748239989950721858889907213993996188899145885808845808950890728899291485894588589)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922112.mids PN4.CrossLeaf.Archive.CrossStrict0922112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922112.numeric) 168 88) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922368.mids PN4.CrossLeaf.Archive.CrossStrict0922368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922368.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922624.mids PN4.CrossLeaf.Archive.CrossStrict0922624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922624.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922880.mids PN4.CrossLeaf.Archive.CrossStrict0922880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922880.numeric) 0 114))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 548 158)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2058
namespace PN4.BankArchive.Chunk2059
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2247445; DFS class starts [922994, 189122, 11616]; lengths [247, 9, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(2048,4096),(-2560,0),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255730232290680466388214210079328768651264
private noncomputable def shape : Shape := (BankGlue.unpackShape 511 0x4507632882488838288623888876348824888382886248888076348218882481858848838248886238488838876348218882481808948832882488862384888238885076321858488188215885848818832882185888623188188838876235818488518818488358858832188825818886235885888238880763214588588458850880881488488214588580884508808850880768887268888148848588321848882148588458858088188623148848814884858838188231881848838876231458858840895089089145885808845089089508907288893418818814884858832481888214858840895881886234188188148848588381882318818488388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0922880.mids PN4.CrossLeaf.Archive.CrossStrict0922880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0922880.numeric) 114 142) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923136.mids PN4.CrossLeaf.Archive.CrossStrict0923136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923136.numeric) 0 105))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 706 9)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2059
namespace PN4.BankArchive.Chunk2060
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2247958; DFS class starts [923241, 189131, 11616]; lengths [279, 82, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329563641574484125319335044198393056358400
private noncomputable def shape : Shape := (BankGlue.unpackShape 721 0x5036745818851881298298429851882987418858188298764518821888518288210880881808845828851882180881886425888528821888294883674189518912989418958298714889481897645189218985189210899189418951892189189642588852882189829488036742918829150880885088088429188291588588742982918829488764215808850880881588588215048387884838788043883678887688843883688678878850483688788483688688043883678887688288438836788867288878815087880487884878850788487880487688848768884215885881882150880638896895038868903868938689158088508808864215885881882150880748897488950789789074828897482889158858088294818588364729189298729105889929189472982987129892986742105889910899201548388483688678889901584878899420189918920158789991089974218908921058899108992948189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923136.mids PN4.CrossLeaf.Archive.CrossStrict0923136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923136.numeric) 105 151) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923392.mids PN4.CrossLeaf.Archive.CrossStrict0923392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923392.numeric) 0 128))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 715 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2060
namespace PN4.BankArchive.Chunk2061
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2248680; DFS class starts [923520, 189213, 11616]; lengths [225, 65, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178758651325284724067845425455379100233728
private noncomputable def shape : Shape := (BankGlue.unpackShape 579 0x036751298294882914088088408808398529188291488488751829829184882958188765124808848824088088488214058368878858738838805388367888678878853883678887688288405836886885388368876888053883678886788788538788367888762888688140788788076888768884076888758880758688875868858852148848818488214038868903868963889403886890386896385889148088408808865214884881882140880758288975828894078978907583889758288914884878829518818488367512908991294089089951298929148897152982908991582989765120488908992104587388857883688768889914089075888995120898921048689991480899652108991892140890789991488929518914889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923392.mids PN4.CrossLeaf.Archive.CrossStrict0923392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923392.numeric) 128 128) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923648.mids PN4.CrossLeaf.Archive.CrossStrict0923648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923648.numeric) 0 97))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 797 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2061
namespace PN4.BankArchive.Chunk2062
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2249261; DFS class starts [923745, 189278, 11616]; lengths [82, 45, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-2560,-1280),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206311050085927576466931729283066913386496
private noncomputable def shape : Shape := (BankGlue.unpackShape 253 0x6729145039688396883906788867888506397298886397298886039729829839729829839029829845039688396788839067298886729888539067298886729888639072982987294882983902982982914587088850880768897688945088088508788706886889729145885863989458688568863908892914858958489)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923648.mids PN4.CrossLeaf.Archive.CrossStrict0923648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923648.numeric) 97 82)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 862 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2062
namespace PN4.BankArchive.Chunk2063
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2249518; DFS class starts [923827, 189323, 11616]; lengths [552, 120, 93]. -/
def input : Box := [(12288,14336),(7680,8960),(0,1024),(-1280,0),(-2048,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248560805540979643941688461871433387977832689664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1529 0x450367481858298481887485882987461888658182881858288428821858689688364788758182985829848758887465888658182885821888428825868968803647182981887129829580881298298478871829829847612882588818288218689688761205885880882504884818804818a48a50880848812088825088088588216588965088088961858818836471829829871298295882918847887298298476128825888218886218882987612508808858825048688488048a48a5088048882158850880881858826158850880889618588188503675182981290882948088518812982985718887129829829867512882488812048848848088240581885818a05818a58a40880588582a8521888124888240880878948875182881208882048848689480882958188365718298298712948829483982918857887291882987561288248882188861240880884882405848a58488058a58a40880587885882148840880689818488526188968826148840880789896184881880367129405885885088083968829450839803968839a503968839a039aa12945885882945808850880878971294858829465888586892918488671240518818a51848aa5018aaa4508808182a850188182a8018aa2a45027a882a7880aa50aaa12450880871889508718890187897a94588580882450718a97a907a9a507a9aa4570888708885708887a9712405885861889508618890618896a94580885088086892450638896a906a9a506a9aa450868806886a8506886a806a9a291485894588589367129458390885390883906888294503988390a6885390a68839a29145885884587885788739088972914858846588865888291848876124501848a1848a0a1488a50a1588aa450880218a82188850182a8218880a2a7882a4502a7882a8aa21456088960388895601888960aa94506a9638a90aa56a9a1458688568860889456088860a88560a2880886a9261457088970188895701888970aa94507a972a890aa50aaa961458858728894570888708885708887a91485894588589)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923648.mids PN4.CrossLeaf.Archive.CrossStrict0923648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923648.numeric) 179 77) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0923904.mids PN4.CrossLeaf.Archive.CrossStrict0923904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0923904.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924160.mids PN4.CrossLeaf.Archive.CrossStrict0924160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924160.numeric) 0 219)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 907 120)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block11 PN4.Local.CapBoxData.ok11 352 93)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2063
namespace PN4.BankArchive.Chunk2064
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2251047; DFS class starts [924379, 189443, 11709]; lengths [376, 223, 111]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(-1280,0),(-2048,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248560805540979643941688461871793681445580468224
private noncomputable def shape : Shape := (BankGlue.unpackShape 1419 0x54036548788478872982985848788567488878847628886886721088588188218887218882983645878857887291892984588587298846758288588587885762888688672108991892189872189829803657291882987294139881390883908829148848857298872963988298567214884881488821888721881882986724105838a58a058a58a10aa0aa4105885828805885828810582a858a058a58a24108870889107897a907897a94188188724108860889106896a9608a9418816088868829188365729189298729140890899291488957298298729189298576214889148892148891896218918929867241058a9910a991405889058a992410899107a99914889721408906a9991486089892918940364729188298729153983908858396882915885884729887291882984762158858818821881882618896886721504838a48a0aa5048a48a0aa150848804828848a50848288048a48a21508807897a957088907897a91588588721560889608a9563889608a91586885868829188364729588298729518910899295818947298872918929846725189189581892581898725808958829867251048a9910a99510488991048a992510899107a999518918972510899106a99951891089929588036729541390688a39608881390aa39a41390aa39a1aa295417887881708887398841739088873988170398a9739a97296541881884188139a3983958489295488489672a4510aa0aaaa254107a9a7a91aa41aaa45170888720888817a87a8517a87a81aa725416a96a91aa41aaa541608a8608a816a0886a38088416a0886a382981aa29541881768887884176888788936729451039a9910a995139a91a92945108991089951708989170a9997294165888951896139899295189489672a4510a99aa24510a991a9a45170898917a89517a891a9724510a991a9a45106a89916a0899516a08991a9294518917089895178899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924160.mids PN4.CrossLeaf.Archive.CrossStrict0924160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924160.numeric) 219 37) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924416.mids PN4.CrossLeaf.Archive.CrossStrict0924416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924672.mids PN4.CrossLeaf.Archive.CrossStrict0924672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924672.numeric) 0 83)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1027 223)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block11 PN4.Local.CapBoxData.ok11 445 111)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2064
namespace PN4.BankArchive.Chunk2065
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2252466; DFS class starts [924755, 189666, 11820]; lengths [480, 47, 13]. -/
def input : Box := [(12288,14336),(7680,10240),(1024,2048),(-1280,0),(-2048,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248560805540979643942926420800544987701502308352
private noncomputable def shape : Shape := (BankGlue.unpackShape 1079 0x145076248388823888268887624838882388826888076243883188185884838838248882648388388876243883188185884838823848882648388885076235818858184883858832882581888263858838868876235818858184883882385818882658388388688076231485884580885088088145885808845088082885082880278882a8318488148848588321848882148588458858689188263184881488485883818863888762314858845868856886208888145885827888450882088852088820aa708883184881488485882318488148588458858689381882631848814884858838188638884507623848883882688876248385884883828826488880762438831881588588384883288248188826483883886887624388358189518918948388328824858882648388388688507623581885814884883858832882581888265838838868876253818931488914889358858832588825818982658388388688076234518816088862888516088862888160828886238a88451208882708888120788a78827a885120788a78827a878812a708882a708883418858841885188188326485888824158858851881620888962889488263458858188745885818848838485896388876234518910899516089891608989451028899102a8995102a89910a993418918945818951891893264189588189824518918951891628899481892634189581894758885718987189931894858963888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924672.mids PN4.CrossLeaf.Archive.CrossStrict0924672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924672.numeric) 83 173) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0924928.mids PN4.CrossLeaf.Archive.CrossStrict0924928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0924928.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925184.mids PN4.CrossLeaf.Archive.CrossStrict0925184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925184.numeric) 0 51)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1250 47)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block11 PN4.Local.CapBoxData.ok11 556 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2065
namespace PN4.BankArchive.Chunk2066
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2253545; DFS class starts [925235, 189713, 11833]; lengths [103, 78, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(-2048,0),(-2048,0),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470312144773342874039359523438164222655536364878425227918340096
private noncomputable def shape : Shape := (BankGlue.unpackShape 361 0x2145072399688972483996889072439939964838838997243993996483888950723996583883899723996583888907239963184891848938997239963184891848938995407239968897239968890723996583883899723996583883899407239964838838997239964838838997023996357899745899938923996345899745899935899914570888702882888570288288870263888826388889457088870288268888570268882688808870263888826388889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925184.mids PN4.CrossLeaf.Archive.CrossStrict0925184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925184.numeric) 51 103)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1297 78)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2066
namespace PN4.BankArchive.Chunk2067
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2253906; DFS class starts [925338, 189791, 11833]; lengths [135, 91, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(-2048,0),(-2048,0),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693186842788143436071587892373405195585729743446683521434808320
private noncomputable def shape : Shape := (BankGlue.unpackShape 451 0x7214506387482989963848789906348298429829789963482984298297899506358298297588996358298758298990632971888297148948999632978829714894899954036896582989635884858298960358298572989297893582985729892971899940634829829748188996348298429829718999630297639898297639189980297654899992976415999999914560888603828838288088560382883828808860328827188883288271888894506388863888603828838288088560382883827888088603288276489988328827648998892914580885788954808840889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925184.mids PN4.CrossLeaf.Archive.CrossStrict0925184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925184.numeric) 154 102) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925440.mids PN4.CrossLeaf.Archive.CrossStrict0925440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925440.numeric) 0 33))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1375 91)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2067
namespace PN4.BankArchive.Chunk2068
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2254357; DFS class starts [925473, 189882, 11833]; lengths [208, 164, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(-2560,0),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206317696225906501046296248318368449329152
private noncomputable def shape : Shape := (BankGlue.unpackShape 743 0x36712940539839678889053967888639729883989929140588950890789997129408958089929148589976204513648758884878874688658288588485826898913647298870189929848729829846721898288728886721089910899218918972018990892989513657018998701298992985788729829875621898288612089089920189901899526898261899618989136710294858899291480899729108992918967102458189518913889458858218989921045885878999104889972104588586899910485889929148899940157624888828876248381894882388826488889905176258381895882388826588889176231488910488993488189231891488938826348818938488688992140563848789963488482989905635885789297899632978829718999991405863888905623888863827888999624051724839989917243993994868899905172539939965888991723996348918938999914058788950788907268889992914089508999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925440.mids PN4.CrossLeaf.Archive.CrossStrict0925440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925440.numeric) 33 208)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1466 164)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2068
namespace PN4.BankArchive.Chunk2069
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2255100; DFS class starts [925681, 190046, 11833]; lengths [340, 45, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(2048,4096),(-2560,0),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255730232290680466388214930666264264208384
private noncomputable def shape : Shape := (BankGlue.unpackShape 769 0x4507632485888248581884883288248886238883887634821898248588831892488862388838807632481858848824188158858088481883248882481888623488481883883824888763248189488241891089948189324888248189862348848189388238885076325188148848818825188148788408808858188325888251881848818862358188581883883825888763125848889251891480899581893218982158891896231895818938832882189807623145860888560888608884508808850868860788788088145088072888728885706882688808870263888826388880884507887880726888872688885072688887268888702638888263888808288314858848588145885884588587883214884858818821458858608894580885688608891488488623148588485881458858845885883188188231881488488388762314058890586889914058788905788726888899314808991408908993214889189214089058899148896231485889148588931891892318914889388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925440.mids PN4.CrossLeaf.Archive.CrossStrict0925440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925440.numeric) 241 15) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925696.mids PN4.CrossLeaf.Archive.CrossStrict0925696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925696.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925952.mids PN4.CrossLeaf.Archive.CrossStrict0925952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925952.numeric) 0 69)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1630 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2069
namespace PN4.BankArchive.Chunk2070
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2255869; DFS class starts [926021, 190091, 11833]; lengths [144, 124, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-2560,0),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774953537945384319313268770562248089300992
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x2145036788967298993674888967482989903629896297488993648298964298297899503672982989672918899367185882989672958189990362971888962971489489993629718889629714894899954036718889674298298993617889967481899903675829829896729581889936175888996712958899940362978896297481889936429829896429789297189990362971881889629714589954899993629718918996297140999999145067889673888903867889638788950638788967382883889063788721888896378872188828894053689678893689672888956387889638728889506378872188889637887218988906372888721489489828896372888721489982889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925952.mids PN4.CrossLeaf.Archive.CrossStrict0925952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925952.numeric) 69 144)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1675 124)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2070
namespace PN4.BankArchive.Chunk2071
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2256404; DFS class starts [926165, 190215, 11833]; lengths [136, 116, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-2560,0),(-4096,0),(-4096,0),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357856766682657392119769100830189704251798676809424356536320
private noncomputable def shape : Shape := (BankGlue.unpackShape 503 0x62145073629882989723996889073629829829689973629829829689950762399381883298997239963883899073629148948929188296148948999723996348914894893188994507362982982968997362982982968990736294882982964818899736294882982964889950736295882982965818899736295882982965818999072399631489589148958931889972399631489914899318999145078972889072688897268889507688972688890726388388688972638838868894507268889728890726888972688895072638888972638888907263818838868897263189189388688929145088087895087899540880789789407897899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0925952.mids PN4.CrossLeaf.Archive.CrossStrict0925952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0925952.numeric) 213 43) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926208.mids PN4.CrossLeaf.Archive.CrossStrict0926208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926208.numeric) 0 93))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1799 116)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2071
namespace PN4.BankArchive.Chunk2072
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2256908; DFS class starts [926301, 190331, 11833]; lengths [523, 1, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(-5120,0),(-8192,-4096),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726924763614303775556151767816020998934323665907507200
private noncomputable def shape : Shape := (BankGlue.unpackShape 1047 0x057361504288268868842882688688402882882088088024588588548848824588588458858815024884882488820880880258858824885886154028828802788788288420880882088088024588578878854878848842588588258858815024884884288288240880884880245885885488488248588548883610548288488548848802588588248858810528885880288288610548288288458828802588588248858810528828828802588588288367142508880882508808805885882405885880588588408805885881248088048882048848805888714288208882048848804888102882882088088761425088858825088088508808824508808805788788578876888450888058858812408850888480882408805885884088088612408808848088204884880588812048980882048880885763140528885880528828825885880428825885884288258881405288828802588588258858804288258858842882588831054884884828802488848810428825888482880428828848288613048288488048288488302884880248882883102888088102888028887631420885882058858805888420880882058858805888142088088205885880588588240588805788788587884088058858831428820888248088488124088088480882408805888480883612480884882480884881248882088861248088488240880880881248088820888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926208.mids PN4.CrossLeaf.Archive.CrossStrict0926208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926208.numeric) 93 163) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926464.mids PN4.CrossLeaf.Archive.CrossStrict0926464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926464.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926720.mids PN4.CrossLeaf.Archive.CrossStrict0926720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926720.numeric) 0 104)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1915 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2072
namespace PN4.BankArchive.Chunk2073
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2257955; DFS class starts [926824, 190332, 11833]; lengths [975, 19, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(4096,8192),(-5120,0),(-4096,0),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726924854959549905312492319492669026094052916997414912
private noncomputable def shape : Shape := (BankGlue.unpackShape 1987 0x0573615042688688288246888468882408808804884880542882882468884882548846886884588588150488288208808802588588258858861205478884788788457887885788788504788788478878804884882504788788478878804788788476888768880457888588548848812054884885488488504884880880254884885488488254884885488836102548885488824885880258858825884881054888288028828861205488488485880548885882054884885848804885881024885882488802588488258887631240588586885086880688673888840588588508808824056886788856788867888506788867888067388886738888405885880588587881240578876888576888763888850768887638888076188887632882188838868840588588058858788240576888762888857638888762388888507638888763888688076238883886887623188188838868840588578878805788788578876888312408858840880882408805885880488488124058858850880884088088240588588503886890689678890458858848588631240885088088408808824058858850880880488488124085885088088408808824058858850880880488488312485890882058848808812094880882048848808857613204568868856886884587885688678880548848845885882045788788578876888458788578876888054884884588588302548846886884588588542882882486884882054788788476888763888854884788768880458858845885883120488488058858802588488258881204588588458858805488848820548848854884880488488613204884880488488204858848588048848832058858808820584885880881320880882048848808832088820588808876312405688688568867888506788867388880673888867388838840588588058688586882405678886788856788867888506738888673888806738288838867382888388405885880586885868812405768887638888576888763888850762388888762388886880762381888388688762381883882388862888405878858788057887688857887688824057638888762388886885763888876238888850762388838868876238883886880762318818838838288628887623189189388382886288840587885878805788768885788768883124088508808840880882408805885884088088124058858850868906896788940880588588240588588056896788956896788904858848588613240588588508808840880882405885885088087894088088324058885088088480882405885885088088048848831240885894882485890881240885890882048589488088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926720.mids PN4.CrossLeaf.Archive.CrossStrict0926720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926720.numeric) 104 152) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0926976.mids PN4.CrossLeaf.Archive.CrossStrict0926976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0926976.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0927232.mids PN4.CrossLeaf.Archive.CrossStrict0927232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0927232.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0927488.mids PN4.CrossLeaf.Archive.CrossStrict0927488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0927488.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0927744.mids PN4.CrossLeaf.Archive.CrossStrict0927744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0927744.numeric) 0 55)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1916 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2073
namespace PN4.BankArchive.Chunk2074
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2259945; DFS class starts [927799, 190351, 11833]; lengths [269, 13, 0]. -/
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-16384,-12288),(-16384,-8192),(-4736,0),(-4736,4736)]
private def inputKey : Nat := 37316124044318315794704882946821142537835797247699676938703730340727877558272
private noncomputable def shape : Shape := (BankGlue.unpackShape 563 0x72590497315628828828862885288816258885288862885881365288288528828862588588528828836258885288288652888528884971356888568883568885688831652888528886588588165288852888568288688590749136886886288388496132882883288288135885288835885887491368868836886884961358828835885881358858835885885902491376528885288860885887652888528886588508883765288850888608858876528885288865885884913672885887588588675885887588588367288588758858867288588758858824973165885088865885881658850888658858831608858860885881658858865885884931675885887588588675885887588588167588875885887658858868588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0927744.mids PN4.CrossLeaf.Archive.CrossStrict0927744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0927744.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928000.mids PN4.CrossLeaf.Archive.CrossStrict0928000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928000.numeric) 0 68))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1935 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2074
namespace PN4.BankArchive.Chunk2075
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2260512; DFS class starts [928068, 190364, 11833]; lengths [567, 151, 0]. -/
def input : Box := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-12288,-8192),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067124932358145266853013692991289903424364278253117440
private noncomputable def shape : Shape := (BankGlue.unpackShape 1435 0x1763425908805985982590796919879691980597985978842590885908820597969498597969488059796985978688432590788788590882590788788590883259079391485888739813948839859079239887848388259074869943886388518887489451888563881881885907848268887488482688188643205968859684985908825904968849688590688498320596178881478839788394885963981483978839488590687288483886848387882590679488478873188288138838864894788738813883880596788748288482885967897481884813888432590491788849178839859049788497882590497388388497388388590497884978832590139478588756888562982982983947887688568881439785883975688856829868839478875886858859037188129887248188842882168881884738831881883178688788751888168588688259047315888688136886886887156388382883868863885388815632882883288288368868863588588352888588475138881881358868868875163883828863883881386886881563288288328828863883886538885388388590742388826388588188426886882651888538886188188473818863885887623881885288865328818838852388188388736425908805985982590188805985984259088590882590179881788805978859788642059859805985982059796985979698059788597984259088590882590781488878148880597814888597848188364205985985908825901688816888590168886818842590188188590188188259013978488398139487883980591387883885913848788388642590880598598259061881487883886188148388805967887818859684817888425904918849188590497884978859201478388738688368868837884878814783887385883688688348788487880147887386883688688378848788417887881738836886883788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928000.mids PN4.CrossLeaf.Archive.CrossStrict0928000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928000.numeric) 68 188) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928256.mids PN4.CrossLeaf.Archive.CrossStrict0928256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928512.mids PN4.CrossLeaf.Archive.CrossStrict0928512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928512.numeric) 0 123)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00092.records PN4.Certificate.Domain.DomainBlock00092.all_ok 1948 100) (Key.domain PN4.Certificate.Domain.DomainBlock00093.records PN4.Certificate.Domain.DomainBlock00093.all_ok 0 51))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2075
namespace PN4.BankArchive.Chunk2076
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2261947; DFS class starts [928635, 190515, 11833]; lengths [375, 112, 0]. -/
def input : Box := [(12288,16384),(0,5120),(8192,12288),(-10240,-5120),(-12288,-8192),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067124932358145266853013692991289903424364278521556992
private noncomputable def shape : Shape := (BankGlue.unpackShape 973 0x1763420598598059880259796985979825985984205985980598598205979699597880597869859788435920788808825907888590883590278139839878483882781887848802597488458856888597948381885927848878483886430259859825985982059688598059859830259681483983985968483882596818859684880259648847887388188596789478871883882596848859684878843590249139884978824918849859204978849804978849835902143978839756888685883947887588688473881388873188158883168881688688213948786883948788478188173886838837887880592475168888168858871563883883885688816388538886588538884738863885887638188538886358818853188188388592478188701888068188688478688736881886388388376420598859802598598259859845902882885902188788218878864025985985928802591398859168882598591884590218818828805921394878839813848788388259139885913848788388764205988598025985982598598459028828859027818878488278878864025985985928805926814888684818825968188596818845902491884982880592147887388368868834884878841788817388683883788788592148308883881487868848388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928512.mids PN4.CrossLeaf.Archive.CrossStrict0928512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928512.numeric) 123 133) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928768.mids PN4.CrossLeaf.Archive.CrossStrict0928768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928768.numeric) 0 242))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00093.records PN4.Certificate.Domain.DomainBlock00093.all_ok 51 112)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2076
namespace PN4.BankArchive.Chunk2077
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2262920; DFS class starts [929010, 190627, 11833]; lengths [480, 172, 0]. -/
def input : Box := [(8192,16384),(0,5120),(12288,16384),(-10240,-5120),(-12288,-8192),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067124932358145266853013697943125618429611292441468928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1303 0x0762413088085983088088130598598059859788305985980598598134808848085983480884808598231459088059859788408598059859788415908859815907887848288059798597881340880859845980598598340880859840880598598631240598598059688596878840880598598420598598088205968859683880598598124059859805968788596878488408598059859688420598598088205968788596878805985968831245908805978238885972483888348288482884059859805985978289420598598059859820593818859318817888059859397884125907884978805985982590880598598120597248882481888597418821888418821688688188059788597288188205972488831884828859478388738831886880597885972884828876134259808820598598059859842598088259078878805985984320880882598088320598598059859820598598059859841325985982590885983259808825985981325907848878805985978825907848188784818859078878832590788805985982590788805978859788643125908805985982590880598598125908859088259088059859831259068487886948805968859687882590683886880596885968812590687848868784880596878859681882590684878868805968788596848843125908859088259088590881259049788498590882590885908831259047838873868836886884788768868388059728948268895974818848681882590318814878881483883880593978488594398397881259074188138868841881368868868588478388713886881368886885907188148848688718488148388486882590478873881688388478871881688388590748688486838847887688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0928768.mids PN4.CrossLeaf.Archive.CrossStrict0928768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0928768.numeric) 242 14) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0929024.mids PN4.CrossLeaf.Archive.CrossStrict0929024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0929024.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0929280.mids PN4.CrossLeaf.Archive.CrossStrict0929280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0929280.numeric) 0 210)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00093.records PN4.Certificate.Domain.DomainBlock00093.all_ok 163 172)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2077
namespace PN4.BankArchive.Chunk2078
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2264223; DFS class starts [929490, 190799, 11833]; lengths [983, 22, 0]. -/
def input : Box := [(8192,16384),(0,5120),(8192,16384),(-10240,-5120),(-12288,-8192),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969704732200384942814941497006962211611356816236544
private noncomputable def shape : Shape := (BankGlue.unpackShape 2009 0x20743156208882088826886886250888588520888288162508885885208808828862588588520888288315620798798088207858878588088260880886808862508808850888520788788088208808816250796987969808850798788088520784887848807887882088865208808820888520788788088208884135620880882048848808862088820888652048880882088852048788488088208883652088088208885208808820888652088088288520880882088815632064884839788648948398068788684882067894788785886487884878806788784886788487883203945887588588451888539781887880758838874884853888204785887528885138888457888571881388878807485884852888478875885188836207888088207885880886204878848807888205788858808836520168881880188188208808852013948881398803818838188203988088652068148884818806878848698208808852014878588483881487884838807488481884878188204888088731456288208886828856028828802788828860880288845608808868865028828808850288288088415628820888688562880886881652088088288502788828828856028880288288608802888143650288808850288288088652088088288520880882883650268488688288028885021548788839848785882139839848785880288288650268488684882868820880885024588578188847887856888248788487880288288346508808850288288088650288288028885021398818821881880288288465028880885028828808865021884882880288850214858838848781882188481880288288071462358858838823588588388263508885088835088850888635885883588588432685886886258882588832650888508886088588625088808825088850888641325885882508885883258858825885881235086880885078868788088350888508883250880880858825086880885088088341250888588250888588125078878488088508808825083880885088088142508885882507848878481880885087880884520888288250784887848808850878808874136288528886258885288836528885288862885288816325088850888250888508883520880882885208808828836520880882885208808828862508885088852088088288461352882882588588352888528828831520880882885288815208808828852088088288613520688808820880882506878868808850868808835208808828088520688806888208808831520784884878807887882088088520388388039848820880881520748848188487880781887848820880885204878848788078488487882088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0929280.mids PN4.CrossLeaf.Archive.CrossStrict0929280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0929280.numeric) 210 46) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0929536.mids PN4.CrossLeaf.Archive.CrossStrict0929536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0929536.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0929792.mids PN4.CrossLeaf.Archive.CrossStrict0929792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0929792.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0930048.mids PN4.CrossLeaf.Archive.CrossStrict0930048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0930048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0930304.mids PN4.CrossLeaf.Archive.CrossStrict0930304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0930304.numeric) 0 169)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00093.records PN4.Certificate.Domain.DomainBlock00093.all_ok 335 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2078
namespace PN4.BankArchive.Chunk2079
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 2266235; DFS class starts [930473, 190821, 11833]; lengths [481, 136, 0]. -/
def input : Box := [(8192,12288),(0,5120),(8192,12288),(-10240,-5120),(-12288,-8192),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631434272361196687094811907827718621840298240663552
private noncomputable def shape : Shape := (BankGlue.unpackShape 1233 0x174632059498596885908820598598590883259049718884971888590498491882590497884973888590498497886320596399148397883948859639839148788488590683848863883188481882059648198478817388878859648789478871388818859064884821888684873888359201473988397568298688588394788756888814739688398397658852988568883947887688588031487884884188127888788314876888487884178881768858876888259047138868818871635885885328828838836588588685881356888588358858847135886886881388871563883288288368868863588588538881356888568885688388590472688887216858838868388123888388473818838875638831881886838813588588538884360592882598598025985982598598605928859288025985982598598360592769398976989259769399859687895902714888188738488827148398398188714888860592748698948789259769895976989025974818885974818882597481388849859748188837640259859825985980259168885918825916839885916888459201881880885920139788398139748883980138488813848788388640598259859802591885982591885918845902882885902188188271888188764205985985908820591684838868859168487886838859068148886814888459204918849188049849859201473888736886883883788748881473888736886883858837887488801438837887688834884878814788736886883883488487884605928825985980592882598598602597188959188259718885971888590271888718882714888871888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0930304.mids PN4.CrossLeaf.Archive.CrossStrict0930304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0930304.numeric) 169 87) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0930560.mids PN4.CrossLeaf.Archive.CrossStrict0930560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0930560.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0930816.mids PN4.CrossLeaf.Archive.CrossStrict0930816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0930816.numeric) 0 138)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00093.records PN4.Certificate.Domain.DomainBlock00093.all_ok 357 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk2079
