import CrossFrames3815424
import CrossFrames3817472
import CrossFrames3819520
import DomainBlock00349
import DomainBlock00350
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData050
import PN4.LocalCapData051
namespace PN4.BankArchive.Chunk8384
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9165056; DFS class starts [3815464, 715286, 51841]; lengths [43, 79, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,2048),(-2560,0),(8192,12288),(-12288,-8192),(2368,4736),(-2368,0)]
private def inputKey : Nat := 28948400188629917410912461882544814295141710323990307194558627049671994916864
private noncomputable def shape : Shape := (BankGlue.unpackShape 243 0x045136092989629790989362909892967989361092982909891609294889629098953610929798290989162979094889629790989361092979829098961092979488290979895430168929868916029829892968930612988968960129798298298943061889860129829829893061298898601297982982989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815424.mids PN4.CrossLeaf.Archive.CrossStrict3815424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815424.numeric) 40 43)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 534 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8384
namespace PN4.BankArchive.Chunk8385
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9165299; DFS class starts [3815507, 715365, 51841]; lengths [372, 82, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(-2560,0),(8192,12288),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715393039469506920995480717205962801928996158193664
private noncomputable def shape : Shape := (BankGlue.unpackShape 907 0x7064517923098098388792388817923809838827938885179230980983809827938879817923098096893809827938879896451388838188513879288288138288288452389895238983829860451320768964888786880786887882760488809860481884880488876886088823786887688609883878813026784887986788826788882706488968860485884880488870886088823098709860988387885123076584889645885818848588768868870645885818896488860451881288851238888120388888458858804588581884883076896887887068986014888808823097887609886098098309878813026748588458851881887948588678488798267848878868820764588158889645128881881520388882038888588458851881887648886458858848806784887986788823096887098609809830986885413028882078688808838208881302788882078688808832882078888431028888120788882883102688888120768868880882088804512360989679893868923888136209889260989689238885123609896790989638098923689678893881362098892609798960989236896098968954318812888310888120888843818830882108888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815424.mids PN4.CrossLeaf.Archive.CrossStrict3815424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815424.numeric) 83 173) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815680.mids PN4.CrossLeaf.Archive.CrossStrict3815680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815680.numeric) 0 199))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 613 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8385
namespace PN4.BankArchive.Chunk8386
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9166206; DFS class starts [3815879, 715447, 51841]; lengths [65, 57, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(8192,12288),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715393039469506920792656621131667886413501979181056
private noncomputable def shape : Shape := (BankGlue.unpackShape 243 0x329097648588488645885884858827609453189179893189129895317989129893189129899609453129891270980987889312989120988953129891209788098931298912097880989095431891298931298929189432982983298298760945885880945885886094512889189512388891288909458852888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815680.mids PN4.CrossLeaf.Archive.CrossStrict3815680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815680.numeric) 199 57) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815936.mids PN4.CrossLeaf.Archive.CrossStrict3815936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815936.numeric) 0 8))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 695 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8386
namespace PN4.BankArchive.Chunk8387
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9166450; DFS class starts [3815944, 715504, 51841]; lengths [0, 1, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(12288,16384),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870712010660518587331964743822793400405779254624256
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 752 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8387
namespace PN4.BankArchive.Chunk8388
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9166452; DFS class starts [3815944, 715505, 51841]; lengths [37, 50, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,-2560),(12288,16384),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715484384715623384853250448620966008061155149365248
private noncomputable def shape : Shape := (BankGlue.unpackShape 173 0x10762945139098392981390983909899629453910296788829829098391029678882980929892945391098298391098298976294539839892945889629453901888390188892945398892909764588948964588945889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815936.mids PN4.CrossLeaf.Archive.CrossStrict3815936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815936.numeric) 8 37)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 753 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8388
namespace PN4.BankArchive.Chunk8389
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9166628; DFS class starts [3815981, 715555, 51841]; lengths [51, 75, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-12288,-8192),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841943633116256769411914083243969281148490923987031526786220032
private noncomputable def shape : Shape := (BankGlue.unpackShape 251 0x02457913096298929096594999329098296098979310962989092981609295949992909689954179230980968930980982793098688798941792309809689093882793098098793889245307912982987987901296892981298298307912982987987901296892981298298945130887928823888130880279888238889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815936.mids PN4.CrossLeaf.Archive.CrossStrict3815936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815936.numeric) 45 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 803 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8389
namespace PN4.BankArchive.Chunk8390
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9166883; DFS class starts [3816032, 715630, 51841]; lengths [245, 206, 24]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(12288,14336),(-12288,-10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848605239080743863322011701874169026153227432556983098556416
private noncomputable def shape : Shape := (BankGlue.unpackShape 949 0x310762959439179889962959439102982982989295943910988976295948929489629593948929459892909768865984891726059479130929829096893290982909895943790188879012982981889960594179230980983887923888959413878889095942389896205941307629539798397948996295391a29839a2953918839418897296588862939580a829395887260a5793088aa9065791a288a9657828874894a958279088826a0a53068986a9a06a5146a9924898a6520a38810888a5206888820a388108883290976886882760951798917948999609514a991a909514899143889976095880986091582a8909158899594301297882981298801276583807988965380489830880a8538838048987658886580388858827658896583810888588786881276896887882786888905941230765889658138288858878688706581279888965888065124898812a82885812489886582188858830786888076896887882309870986098838788959413028882078688882380888920594613092979879290958832909829790989959430618898601298298298990594162309879098388926388989459382188892760959417938899960959413098209889909594138298997609591890959860959148990945989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3815936.mids PN4.CrossLeaf.Archive.CrossStrict3815936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3815936.numeric) 96 160) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816192.mids PN4.CrossLeaf.Archive.CrossStrict3816192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816192.numeric) 0 85))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 878 206)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 641 24)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8390
namespace PN4.BankArchive.Chunk8391
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9167833; DFS class starts [3816277, 715836, 51865]; lengths [45, 45, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,-1280),(12288,14336),(-10240,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801401503130050349564100634811878552313736384671045926912
private noncomputable def shape : Shape := (BankGlue.unpackShape 179 0x10672945391098839109885391790988391098829395410298298298102968829829841029829829810298298298792945391098839168985391609898391689867293948829390458858848829748839488290967839189788)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816192.mids PN4.CrossLeaf.Archive.CrossStrict3816192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816192.numeric) 85 45)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1084 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8391
namespace PN4.BankArchive.Chunk8392
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9168015; DFS class starts [3816322, 715881, 51865]; lengths [90, 92, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087453607700273772563948794030192827228487292725869856864354304
private noncomputable def shape : Shape := (BankGlue.unpackShape 363 0x024579130929689290967948993290982909689793109296890929812909648892909689579310962989092981609294999296098979310962989092981609294889290968945179230980983882793888179230980983882793888517923098096893809827938098817923098096893882793888245307918887901298298188307918887901298298188530791298887901296892981298830791888790129829818845138288813828885308810798880138888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816192.mids PN4.CrossLeaf.Archive.CrossStrict3816192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816192.numeric) 130 90)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1129 92)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8392
namespace PN4.BankArchive.Chunk8393
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9168379; DFS class starts [3816412, 715973, 51865]; lengths [397, 218, 147]. -/
def input : Box := [(0,2048),(0,1280),(0,1024),(-1280,0),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502776488713105719681707239858586962116608
private noncomputable def shape : Shape := (BankGlue.unpackShape 1523 0x054130762939479aa962939a293945aaa2976390488839863904aa83904888276a9a0764aa9a76420a388108882a10a884201988820588886a420a388108882a10a8832909768861898276091479aa996091a9091430985aaa970961248889189609124aa890912488893107629439a996a29439a976293948929489629394a929394890929678391897881670a2a40a38a9a709294592088892a0a42a1a892670941a99a790941a996709148990914a990974891489943106729543979a39a48391882954aa43918839a7929543968939a4839867293948829395488488297398395880929678588788160725a4aa54aa4179a81a288a2754aa43879a3088aa75402a880a848208885a40a8a07925a4aa54aa46a96a927954aa4386a96a975482884885406a880a8486882670954138891a948179890954aa4138891a9790954138891a94818967091588909154888909781588913067294539a39188539a3982954aa439a39a79295439a39a4398398672939488293950a8088729829395886702a5a4a1a825a4a3088a54a0a84208882882a0a5a4aa0792a5a4a6a92795a4a6a9745288858854a6a846886883290967818978826709541a91a94179891890954aa14aa97909541a91a9418918967091588909152a8288909781588954301297868829788298012763048880479a79a48896304aa80a4588a304888045886a9488760384888860384288a3880384888276381488896301888140880a8488381488876886881276896388878688278688830129786882978829188012764380a89964a94380a897640889489640a8940889276438899643810a88943889678188788127689638048988786882768968878843016297882982968829801267548388488534884aa438838088795384884886758850488848878588267548885483884887954888678878821678388798678881678888301296788829688298012673048884588588305a8854aa40888795384883886704888054888878588267458885438884887954888678878812678388798678882786888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816192.mids PN4.CrossLeaf.Archive.CrossStrict3816192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816192.numeric) 220 36) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816448.mids PN4.CrossLeaf.Archive.CrossStrict3816448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816448.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816704.mids PN4.CrossLeaf.Archive.CrossStrict3816704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816704.numeric) 0 105)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1221 218)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 665 147)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8393
namespace PN4.BankArchive.Chunk8394
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9169902; DFS class starts [3816809, 716191, 52012]; lengths [278, 42, 21]. -/
def input : Box := [(0,2048),(0,1280),(1024,2048),(-1280,0),(12288,14336),(-10240,-8192),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406191841400398042502776488713106957640635991170340442095616
private noncomputable def shape : Shape := (BankGlue.unpackShape 681 0x0541230761384888961348842882a82388813824888867887880761427988279a8248889612a4588a24aa81246a96a94882488876214888886214088a81882148888306788880768961888786882309788097868838098123067413888941382a8897941889678388788067412a88914a94a979412a889674288942a897489428893067887986880678124898879867888230968809678880938814230675488854818848879548886788788067514888488514aa2a84188128887951488848867588524888488785883067888806781887986788823067458885418884887954888678878806751488814888514aa2a814288887951488814888672588825488887825888306788880678188798678884230968809678880982309688609788098098453012888812078688882088830128888102678888820888530128888102678878882882088813028882067888882380888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816704.mids PN4.CrossLeaf.Archive.CrossStrict3816704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816704.numeric) 105 151) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816960.mids PN4.CrossLeaf.Archive.CrossStrict3816960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816960.numeric) 0 127))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1439 42)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 812 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8394
namespace PN4.BankArchive.Chunk8395
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9170583; DFS class starts [3817087, 716233, 52033]; lengths [93, 94, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771280889856200960074731145423954079887815125093497155377709056
private noncomputable def shape : Shape := (BankGlue.unpackShape 373 0x2790546310929798290981290979648892909798961309792982909794893290982979098946310929809298109297958829098963109792982909810929796588929098954306188986012982982989306129889860129798298298943061889860129829829893601888960129829829890794516230980983889263889816230980983889263889851623098097983809892638898162309809838892638898745288288523898288453821888382689852386188982386898)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816960.mids PN4.CrossLeaf.Archive.CrossStrict3816960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816960.numeric) 127 93)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1481 94)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8395
namespace PN4.BankArchive.Chunk8396
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9170956; DFS class starts [3817180, 716327, 52033]; lengths [40, 41, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(-1280,0),(12288,14336),(-10240,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801401503130050349570746876202851149936607545206262218752
private noncomputable def shape : Shape := (BankGlue.unpackShape 161 0x26709451387989138298951382989138298909154309820980983098209788098430982098098309820980989790945138298913868995138629899138689967091488909145882588897094880914889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3816960.mids PN4.CrossLeaf.Archive.CrossStrict3816960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3816960.numeric) 220 36) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817216.mids PN4.CrossLeaf.Archive.CrossStrict3817216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817216.numeric) 0 4))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1575 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8396
namespace PN4.BankArchive.Chunk8397
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9171117; DFS class starts [3817220, 716368, 52033]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(14336,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369718946448463920104052744211029248144588800
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1616 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8397
namespace PN4.BankArchive.Chunk8398
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9171118; DFS class starts [3817220, 716369, 52033]; lengths [145, 43, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(12288,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369022048161009838130879753015008986981746688
private noncomputable def shape : Shape := (BankGlue.unpackShape 375 0x453017296886298298297881782982980127659438899659348940218888959438088976594894896594388945989276594899659438894598976886489812764899638598489768868827689648987883012967888297882918801276348845885088088963045885884884502188880218888502178888802188883488548088488674858834884588588748845883882764388588963485884518885188188458858876886488821763889638488388768963888176886887889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817216.mids PN4.CrossLeaf.Archive.CrossStrict3817216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817216.numeric) 4 145)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1617 43)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8398
namespace PN4.BankArchive.Chunk8399
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9171493; DFS class starts [3817365, 716412, 52033]; lengths [189, 47, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(-2560,0),(12288,16384),(-12288,-8192),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848801398510020369022048161009840606797610517632493941702656
private noncomputable def shape : Shape := (BankGlue.unpackShape 471 0x045123076594899659413888945989678489788706591489896594894890659142038888948959412888965941889459893067859879868807659896159881887688688230978876098098609809830987868812306741588858814538885388388485887945885886783887880671452888528828858814520388882038888520386888820388882458858848879145885288848867485881458858848874884818830678188798688067188148887918867887882309688670980980978830986098894531026888828812076886489878807888207888831026888828812067887886880688820788889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817216.mids PN4.CrossLeaf.Archive.CrossStrict3817216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817216.numeric) 149 107) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817472.mids PN4.CrossLeaf.Archive.CrossStrict3817472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817472.numeric) 0 82))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1660 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8399
namespace PN4.BankArchive.Chunk8400
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9171964; DFS class starts [3817554, 716459, 52033]; lengths [55, 78, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-12288,-8192),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209598197428111144433478786031491786467146588722286123812929536
private noncomputable def shape : Shape := (BankGlue.unpackShape 265 0x7290945382983829892045613092979879290945989329097882979098963109297982909812909794959829097989945306129829896298960129798298291889306129829896896012979829829188990451623098790983098098926309879896891623098097983098098926309809896899453018881206898828830188821689889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817472.mids PN4.CrossLeaf.Archive.CrossStrict3817472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817472.numeric) 82 55)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1707 78)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8400
namespace PN4.BankArchive.Chunk8401
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9172229; DFS class starts [3817609, 716537, 52033]; lengths [32, 41, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(12288,16384),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715484384715636677336032393816211750382225581948928
private noncomputable def shape : Shape := (BankGlue.unpackShape 145 0x2760945312989129893109891298999609453129891209786880989312989120978688098990945329829189329829189967094588909451238889123888997094588909452882889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817472.mids PN4.CrossLeaf.Archive.CrossStrict3817472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817472.numeric) 137 32)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1785 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8401
namespace PN4.BankArchive.Chunk8402
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9172375; DFS class starts [3817641, 716578, 52033]; lengths [430, 321, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(8192,16384),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758377213923482651846504919714014626205841276648046592
private noncomputable def shape : Shape := (BankGlue.unpackShape 1501 0x4317062959439170688808872988391072982987882982959413968939839109829862945939188593901888294593985939806295943917898391789896294598598294598598729609459859809459859860929459859829095981762059413760295848829802958829806295889629887620548848138885848388054884818858488205848858488058488588620584878958488058488588290983762909829862982987260958488095886098098260958896098831706592943989592948962959829598062959489962982987290968829098176259041378875988378878894381889059412388889594892590461889943889059418895948962059471889959438890594895948909295987265909418995909489659098590982659094899609809859437016882981881088088170625888288688062882986887206888688206898830176298298688729829817887881076259489598259882659896887268868826898270659859868806898076888788059413762088820888206898827605888088608809876886882376888768883878813072659859868826898276888788276059489598059880659896887608880689823709809876098868837887885943107888288127088808827888310278888288102768887882788820788882059431670989967298298916729098996729899361709298972982989167092999962978995943670888961708897899306718889689601729892987188990594136278989627898932882881362098896270989892368968938845931881689859318816288986205943710968929891762909899729689973109689290981092968929689959437188971068982989370188897102988298905941732882689897388917309820988973889594318817898318817898092959438838188726095941372988276888788931298912709809878890959431891298931298912989609459138895913889094591895918926590943189178993189178999609594818909594889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817472.mids PN4.CrossLeaf.Archive.CrossStrict3817472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817472.numeric) 169 87) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817728.mids PN4.CrossLeaf.Archive.CrossStrict3817728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817728.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817984.mids PN4.CrossLeaf.Archive.CrossStrict3817984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817984.numeric) 0 87)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00349.records PN4.Certificate.Domain.DomainBlock00349.all_ok 1826 222) (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 0 99))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8402
namespace PN4.BankArchive.Chunk8403
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9173879; DFS class starts [3818071, 716899, 52033]; lengths [56, 55, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(8192,12288),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221894953685423462593817688510753325231983667724288
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x70629541390762988689688392983910297882982984139067887896883929839102968829829829541396098939839109829841396893983910982986294539188398539018883908829543983984886029453917898139789853917098983917098982945885398809294588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817984.mids PN4.CrossLeaf.Archive.CrossStrict3817984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817984.numeric) 87 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 99 55)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8403
namespace PN4.BankArchive.Chunk8404
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9174105; DFS class starts [3818127, 716954, 52033]; lengths [203, 69, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(8192,10240),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763134308957716730993652047349611070173381503500288
private noncomputable def shape : Shape := (BankGlue.unpackShape 543 0x531760429829583982948802948588298062948896298298762909829098629098298176240583885880513788487883878831487888148788482885381883801888045885128881388848581882045885618896388948583880485818848588620458857388973889485880485818848809294887264098095818940980958860948809826094889609809831670429829588482980429829588482980742982958897298298762909829098629098298167402588588258880254388310888168884838188513888188253848088388588420588808820573889789588051888588740258882880256388968958825885880929488276409809588409809588640980958897609488098648098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3817984.mids PN4.CrossLeaf.Archive.CrossStrict3817984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3817984.numeric) 143 113) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3818240.mids PN4.CrossLeaf.Archive.CrossStrict3818240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3818240.numeric) 0 90))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 154 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8404
namespace PN4.BankArchive.Chunk8405
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9174649; DFS class starts [3818330, 717023, 52033]; lengths [559, 200, 17]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-12288,-10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753773521333949147806911740744452646098121451430367547375616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1551 0x13706294539188391088853910298883910298829829458398539188391886293948588294880629458398539839718899629588298762045137068880689876482088848288648288298372982982768868978831074862988486897688688729688298147628886887620588808820888602888098274860988486897688688513076582985829865829897629829868876520880882048591884880488852882048880882650880488890658896883729098290982765809858098658098976580988688130762945885398391a829485886294858897629488298629829876204513888aa45838088538aa04581288851a8a458852882a8204586488956a9a45885388386a904588518816a98485886204587388957a9a458857897a90458857897a948588092948832909768882760945885189138a909485886094858897609488098609809845301888017882881883017888801768868827888178885301788788801726888268982768888178828830176298868829818801726485838848588648882648896882764858886897688817268882882788804512308878838823888123078887688688386882387888512307688887608880689830887882378878881230764858886897688876048581884880488806488968830788807688868823098760988688388451388813828885308810288881308820788882388820456138789388963109881487892989561309875829893298298963109789290981709298929789945386088938601888953088601888930618898601789298188904516288981623888985162388892881623098098388926388984583885381883818862045731881298897310988148629892989573109829812909829897310968929812909689296899453878938708895378970188893708897012988188904517898172889851723888978917238098388972889458788538838188092945885883729096588829096882760945138891382889513820988913098209889094581895138891382989609458189518917388999760941891588909488609488098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3818240.mids PN4.CrossLeaf.Archive.CrossStrict3818240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3818240.numeric) 90 166) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3818496.mids PN4.CrossLeaf.Archive.CrossStrict3818496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3818496.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3818752.mids PN4.CrossLeaf.Archive.CrossStrict3818752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3818752.numeric) 0 137)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 223 200)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 833 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8405
namespace PN4.BankArchive.Chunk8406
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9176200; DFS class starts [3818889, 717223, 52050]; lengths [697, 267, 35]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(10240,12288),(-10240,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969683756335334834470785645074423076572274293356896468992
private noncomputable def shape : Shape := (BankGlue.unpackShape 1997 0x13067294539102988839108885391029882983910298829829453988539178983918872945398853916898396188996729458839588294839872948588294886720453140688688067298878967888467888290981467088878867025888288028828870288288098426886882760988689768883140880678878968846882909814678886705888288708809842882768868978851306742958829395aa4298293975889742982939588967294839829488729488298672405aa5380883848aa04512888148a8a45885aa2045748a9748a9a458873588a90458817a97588948578828870245648a9648a9a458851a2881a28824588538a38a485288688092948588329096788788276409158890915aa909481588964098091758899976094818909488609488098130674298295391888429829588742982958896729488298729829867402548a85188825388858820a5a3808805a1288852a8824058858805a718895387a9804588517a98848588704258858825a648a9561a898248563889848588290948832909678882764095880951388984098095886409809588976094880986480980984530168829880146886788824868881688288301888014868828818853016729882982981298801627438838058884838874808848827483889748882674838848874889678881267887896882678888301629829829818801627485884858874888274889788267488878967888126788868826888045123048688846886788088308868823098788812304888486883882388851230674813888488748896788807641881258888481886481889674828887883067888807688689688230987609886883878812306748887896788876048518884880488860488809830688807688868823098760988688388451382882883818851302888206788888238883018881206888828820457130984862989329829897134884868938298957130968962909893290982968997130968962948098932982968994538701888938718895370188897016298929818893071889871029882989045172388898172889851723098098388972388891723098689388972889451888513888138887024563109809814870989298963188148098488956310972989290981709298929709899631097890981097298929789945162388892881638898516230980983889263889816238098388926388982453689601888938608895360188896012982981889360889601298889453888538168883818829094588588329097648886882760945138288913828895130982098891309820988909451898513868991388960945189851387899138899760945881588909485886094818909488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3818752.mids PN4.CrossLeaf.Archive.CrossStrict3818752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3818752.numeric) 137 119) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819008.mids PN4.CrossLeaf.Archive.CrossStrict3819008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819008.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819264.mids PN4.CrossLeaf.Archive.CrossStrict3819264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819264.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819520.mids PN4.CrossLeaf.Archive.CrossStrict3819520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819520.numeric) 0 66))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 423 267)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 850 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8406
namespace PN4.BankArchive.Chunk8407
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9178197; DFS class starts [3819586, 717490, 52085]; lengths [224, 29, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(-2560,0),(8192,12288),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763179980883883321709845912500633454017745885612032
private noncomputable def shape : Shape := (BankGlue.unpackShape 505 0x4530176298868872986881788298170624858848824888628880624888298688276048880886088967887883016729887886298298168829816072485884882488827888072488829828826074888788078986078880885301762982986298829788178829810726453883808853802888380218888438858388645885884886254884838858829827638588868976888207645885838848588658488976886890768868878830167298298298296881688298106274538088388538021888838021888845885388388745885884858827458853883889748848826748848874889678882067458853883884858874858896748887890674888788688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819520.mids PN4.CrossLeaf.Archive.CrossStrict3819520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819520.numeric) 66 190) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819776.mids PN4.CrossLeaf.Archive.CrossStrict3819776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819776.numeric) 0 34))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 690 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8407
namespace PN4.BankArchive.Chunk8408
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9178702; DFS class starts [3819810, 717519, 52085]; lengths [290, 23, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(-2560,0),(8192,12288),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763179980883883321709848388418490956641252845568000
private noncomputable def shape : Shape := (BankGlue.unpackShape 625 0x0451367204888088208882708880882670481884880488870488809867088878823768868876098868836886881360724888288278880278982882670485884880488870488809867088878823768887609886883878851320764588581884858864858897688688067887896882760415828885123888812388884188588041885818848860458858188488098670148888088078982309788760980986098830986881302674588518818848588748588967488878926748887886882670451288818851238088881238888458858804588518818848588074588518818897488488607488488788078982309788760980986098830987688854130288820678888088328826888310278888288120678878868806888207888843106888812608880882688831026888881206788788688068882068888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3819776.mids PN4.CrossLeaf.Archive.CrossStrict3819776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3819776.numeric) 34 222) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820032.mids PN4.CrossLeaf.Archive.CrossStrict3820032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820032.numeric) 0 68))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 719 23)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8408
namespace PN4.BankArchive.Chunk8409
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9179327; DFS class starts [3820100, 717542, 52085]; lengths [97, 106, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316080744135795771403106627364552241343544796548231786938368
private noncomputable def shape : Shape := (BankGlue.unpackShape 405 0x204531670929899672982989167092989962978993610978972982989617092989729899536109729897290982989617092948892970989936109729892909896170929485889297098994536018889610729898298936018889610789829895306178889689610729892982989360129888961029789298290889045136209889627098989328826898136098962098893288268985136209889620978909892368967889388136098962097890989236896788938854318816898318816288984381689831881628898)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820032.mids PN4.CrossLeaf.Archive.CrossStrict3820032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820032.numeric) 68 97)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 742 106)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8409
namespace PN4.BankArchive.Chunk8410
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9179732; DFS class starts [3820197, 717648, 52085]; lengths [92, 97, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-12288,-8192),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357072116993386679747922190249357626282074702795408054173696
private noncomputable def shape : Shape := (BankGlue.unpackShape 377 0x62045371096892989176290989972968991376098997629098997329829689957310962989290981629095889296098991730962989629094889973296098829609899453718897160889298937188917608899729895370188897106298929829893701688889170629896899729088904517368926898973889137689972689897388951730982609890989723888917320988260989689972386888954318817898318817288984138789831881278988290954388381884938188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820032.mids PN4.CrossLeaf.Archive.CrossStrict3820032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820032.numeric) 165 91) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820288.mids PN4.CrossLeaf.Archive.CrossStrict3820288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820288.numeric) 0 1))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 848 97)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8410
namespace PN4.BankArchive.Chunk8411
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9180109; DFS class starts [3820289, 717745, 52085]; lengths [68, 62, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(8192,12288),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221894953685436754873775537669483083889521966727168
private noncomputable def shape : Shape := (BankGlue.unpackShape 259 0x3729609458858809485882960948588094887260945312989127688689788931298912768868978895132982709809809893129891270980980989094531891298931891298953129891298931298912989609451388918951238889128890945885189826094513878991387899513872989913829899609458851898095488488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820288.mids PN4.CrossLeaf.Archive.CrossStrict3820288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820288.numeric) 1 68)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 945 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8411
namespace PN4.BankArchive.Chunk8412
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9180369; DFS class starts [3820357, 717807, 52085]; lengths [38, 53, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,-2560),(12288,16384),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221986298931553218934369365158781205537175136911360
private noncomputable def shape : Shape := (BankGlue.unpackShape 181 0x1076294539102976888298290983910297688829829098929453910982983910982989629543917098978994391098789997629453901888390188892945398892965439894398954894892970965489489458890965489489588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820288.mids PN4.CrossLeaf.Archive.CrossStrict3820288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820288.numeric) 69 38)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 1007 53)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8412
namespace PN4.BankArchive.Chunk8413
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9180557; DFS class starts [3820395, 717860, 52085]; lengths [229, 213, 26]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(12288,14336),(-12288,-10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753773521333994820429976618914728484422135031294993092329472
private noncomputable def shape : Shape := (BankGlue.unpackShape 935 0x310762959439102982982989295943910988962959439718899976295939489295948962959398295982909765984896881706259431076295394a939a295394893946a9962953978939478999762939580a82939588629588298092976886881760a2a502a18838288a02a5416a989a2530689846a99a5048984238889062a574a99a926573088a9a9657388847a895848927609514a991a909514899146a9996095178991478999976091582a890915889609588098959412307658138288858865889768880765124898812a82a8518812489886581248988976582188858865888307688880768868978823098709809838098925946310972989290981709295889297098999594162309809838892638898926594301729829829812988017265380489830880a858380489865803888588265838048989658882765838108885886588976888127688689788276888895943061889860129829818899659430128888102768888820888959438128889062594731096298909298109296588929098995941723098098388972388899926594370188897012982981889996594381788895943889276095941309820980989909594138298996095941387899997609591489909459896095918909598)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820288.mids PN4.CrossLeaf.Archive.CrossStrict3820288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820288.numeric) 107 149) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820544.mids PN4.CrossLeaf.Archive.CrossStrict3820544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820544.numeric) 0 80))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 1060 213)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 885 26)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8413
namespace PN4.BankArchive.Chunk8414
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9181493; DFS class starts [3820624, 718073, 52111]; lengths [45, 44, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,-1280),(12288,14336),(-10240,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969683756381007457529017675371336821221335122681039699968
private noncomputable def shape : Shape := (BankGlue.unpackShape 177 0x107629395410298298298102978829829841029688298298102982982982954391609898391098843916898391689862939451789817098985170989810988967293905488488488293958829739588398290976391898688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820544.mids PN4.CrossLeaf.Archive.CrossStrict3820544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820544.numeric) 80 45)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 1273 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8414
namespace PN4.BankArchive.Chunk8415
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9181674; DFS class starts [3820669, 718117, 52111]; lengths [389, 217, 150]. -/
def input : Box := [(0,2048),(0,1280),(0,1024),(-1280,0),(12288,14336),(-10240,-8192),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358775982527023521056758947233385448816161039227591959003136
private noncomputable def shape : Shape := (BankGlue.unpackShape 1511 0x054130762939a293945aaa6293947a9a976293904aa829390488862939048882939876a0a24aa425aa108882a10a8862a04aa427a389108882a10a882909452882882389832909763988688276091a909145aaa9609147a9a997609124aa8909124888960912488890918913076a29439a9629439a992976394a9394896394893948927a0a6a906a7a967a459a9742a1a894238918893290976139898688267a0941a9970941a999670914a990914899097148991894130672954aa4391a839a29543918839a4839188729543968939a4839896729395488488295398829753988588672a0a5a42a8a205a4aa54aa4387a930a8a054aa417a981a2a854238882a848238887025a4aa54aa46a96a9254aa46a96a9546a80a848608882909548288488329096758887882760954aa4138891a9095416a991a9481896095417a991a9481789997609154884889095189860915889095883106729539a394aa295394aa394887295394aa39488967293950a88293958829739588829096739887881670a2a5a4aa02a5a4a1a28825a4a38a54a2a8402888088207a975a4a6a99075a4a6a99754a6a8468885428884882670951a914aa909514aa91438889709541a91a91488996709152a8890915889709158890985340129678882978829801296788829788298401267304aa80a4588a304888407a9807a98730488840588806a989670384288a388038488870384888088276301888140880a8488384886381488897688688126738887896788826788880126730a84a930489840a89730489840a8996740a8940889748948927643810a889438896438188996718887881267380888789678882678878968843016297882982968829801267534884aa438838088538488488754838848896754884885887588826754838848854888754888967887881267385888789678882678888301296788829829801267530a80a48838048885380488838875384883889670538488885887588826753814888381885388875488896788788126738887896882678888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820544.mids PN4.CrossLeaf.Archive.CrossStrict3820544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820544.numeric) 125 131) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3820800.mids PN4.CrossLeaf.Archive.CrossStrict3820800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3820800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3821056.mids PN4.CrossLeaf.Archive.CrossStrict3821056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3821056.numeric) 0 2)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00350.records PN4.Certificate.Domain.DomainBlock00350.all_ok 1317 217)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block50 PN4.Local.CapBoxData.ok50 911 113) (Key.cap PN4.Local.CapBoxData.block51 PN4.Local.CapBoxData.ok51 0 37))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8415
