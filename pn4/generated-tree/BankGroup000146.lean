import CrossFrames2177024
import CrossFrames2179072
import CrossFrames2181120
import CrossFrames2183168
import CrossFrames2185216
import CrossFrames2187264
import DomainBlock00187
import DomainBlock00188
import DomainBlock00189
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData027
namespace PN4.BankArchive.Chunk4672
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5179201; DFS class starts [2177779, 383582, 28263]; lengths [89, 23, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(0,2560),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178771943808066669263091167765454148102144
private noncomputable def shape : Shape := (BankGlue.unpackShape 223 0x7536120880882488098128828816482982986298298361204884587885871881880488487882094587885876388828809478878812048848586890848820948586890948812964808848829609488094883256148889160488487899609487899561888614880981882951881688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177536.mids PN4.CrossLeaf.Archive.CrossStrict2177536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177536.numeric) 243 13) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177792.mids PN4.CrossLeaf.Archive.CrossStrict2177792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177792.numeric) 0 76))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 606 23)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4672
namespace PN4.BankArchive.Chunk4673
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5179424; DFS class starts [2177868, 383605, 28263]; lengths [650, 300, 17]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(0,2560),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206330988708688446241541990628443497195520
private noncomputable def shape : Shape := (BankGlue.unpackShape 1933 0x7316204518788108788709483884809851087880975838838810788736888388097362882882983268982984571483884388583088813884835888741388328881308688082983028826588868802982984183881328883208689829851753880388368829853883208888753608880883068862488828802982948853288832086896882981703624888288298362458858188485882485884882948688230689648588993086880887036245885884858824858848829485883624518088aa4587885788a2458188518818a458858288294586885688678882306485889645878957897a999306886485884880848588045788718885718887182093888218884572184888872481838848824888572158088583688818821888721068863888036884883648588488486881688638882138836888188204518818689518689160889609788945671848818896148788478872088828895617588857887082882889617028824893882084898720399399038834894892048948908894058857882678888058768985762888826718088897689826094574358189588536888361098928810989432888358218985829874321098961898109893209615848891588960915889091890929168894321898298320916588996091898291895753620918909820988092983609214858088914889209148890918909291688952360989938823096148899936091898091897309261a9145648896a956a9a96145728887a857a8a9145828852882a89092914568867888567888673a98729889230961457897a957a9a999360914588587899091485899091458858789950946758482882588896572888720939909388209189890946472189828872091399918921098989672091399909315999148992091499910948999609457248583884882488872438836091898091894868824838885725638883609189809688586882583888723609145885878890914858890961485889148896309189091891098923609189189109893884509768880972648888850976258888809762318909189892689812940658858865788738985872988056788867389878856732989872988673298938972982982940965738987329898578872988560973298980972988609732918993298909729389298321640587188957329889742882399890571889718209889572399388972139939913883689899640957239989723994838895097239938890972399360971899918999164085880588587288945885896409587885097880972388895488409892914068858850868808689456886098856098860989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177792.mids PN4.CrossLeaf.Archive.CrossStrict2177792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177792.numeric) 76 180) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178048.mids PN4.CrossLeaf.Archive.CrossStrict2178048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178304.mids PN4.CrossLeaf.Archive.CrossStrict2178304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178304.numeric) 0 214)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 629 300)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 615 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4673
namespace PN4.BankArchive.Chunk4674
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5181357; DFS class starts [2178518, 383905, 28280]; lengths [203, 28, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(2048,4096),(0,2560),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255743524773462411583460672976339312074752
private noncomputable def shape : Shape := (BankGlue.unpackShape 461 0x40571388932888714388238889231898857136288848288236884886882368888724138838813608886883609886884188631888188234818848188388507361288921898128892318988726351881088098158088580985188138838863581881885818823658885818838807213609488098096488891368868892316889189189723614058858805885788721888840958788509788097263888881408588580884580985098098164085880588588408808588640958850980978845885809863148088485881488488134884883488488236148588485881488488164888648883688188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178304.mids PN4.CrossLeaf.Archive.CrossStrict2178304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178304.numeric) 214 42) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178560.mids PN4.CrossLeaf.Archive.CrossStrict2178560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178560.numeric) 0 161))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 929 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4674
namespace PN4.BankArchive.Chunk4675
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5181818; DFS class starts [2178721, 383933, 28280]; lengths [115, 104, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(0,2560),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774966830428166264508514512883318253445120
private noncomputable def shape : Shape := (BankGlue.unpackShape 437 0x25401763889288976418851881288288926139959896188907613588588996158288997653298188213993993188188962518813993995818894017648092889248689897641239982399812399388239935880989264188139939996148848890176093294892989260939996399996721399399314085899540989914085899548992139939913958939589945076189928876218889268980721689968921898762148848388388926898507623888926898762358858838892689807621388918992618998762314894891489489318818892631881889689)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178560.mids PN4.CrossLeaf.Archive.CrossStrict2178560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178560.numeric) 161 95) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178816.mids PN4.CrossLeaf.Archive.CrossStrict2178816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178816.numeric) 0 20))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 957 104)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4675
namespace PN4.BankArchive.Chunk4676
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5182255; DFS class starts [2178836, 384037, 28280]; lengths [90, 81, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(2560,5120),(-4096,0),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429406435011830768755194136373382562691564726935552
private noncomputable def shape : Shape := (BankGlue.unpackShape 341 0x16429057389873898573898731848893895029731889829731829893892907318298938973129829488932989429507887188807188871848298188295071888713892982980718298188712982968929862945073189987318893890731899389734188298932989507318993897329188932989073129899329897329148858893298929450738987329893890718929872948829850732989872938929807291892987296318899298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178816.mids PN4.CrossLeaf.Archive.CrossStrict2178816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178816.numeric) 20 90)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1061 81)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4676
namespace PN4.BankArchive.Chunk4677
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5182596; DFS class starts [2178926, 384118, 28280]; lengths [112, 97, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(0,5120),(-4096,0),(-4096,0),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357856766682657392119795685592929498605773457190102207848448
private noncomputable def shape : Shape := (BankGlue.unpackShape 417 0x321645073889731829818890731881889731298298184829895073188188973129829818298907132988329829897312968929648991298294899964507318918997329188182989073298129899732948188294889507329818997329586892958890732916899291899723993164899648991489589991640588578978950872889072889723888996450878907897288950789723888907238889723688889509487894097899162945088088508808789295409809840989296540880878940878907389973899504884884087899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178816.mids PN4.CrossLeaf.Archive.CrossStrict2178816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178816.numeric) 110 112)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1142 97)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4677
namespace PN4.BankArchive.Chunk4678
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5183019; DFS class starts [2179038, 384215, 28280]; lengths [195, 35, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(0,2560),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329576934057266070514580065921532877107200
private noncomputable def shape : Shape := (BankGlue.unpackShape 459 0x507341688658881658288288568862882884185881582985829834182881288258884188185887346582882885618828861288288218884581885188129829834258882581868958845885829807431628828862588828812982968813625088088588258882968836250488488048188487885088088250880885882965885883412689826898126588968826580889658884182981298295887436125888258882188816298298629829836125088088588250488904878895089089215880588918588129658882965885883426188968821658896580899618588188429188129829588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2178816.mids PN4.CrossLeaf.Archive.CrossStrict2178816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2178816.numeric) 222 34) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179072.mids PN4.CrossLeaf.Archive.CrossStrict2179072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179072.numeric) 0 161))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1239 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4678
namespace PN4.BankArchive.Chunk4679
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5183479; DFS class starts [2179233, 384250, 28280]; lengths [142, 30, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(0,2560),(-2048,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219860178771943808066669263090447178518920982528
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x0731652488824088088488258488584885624884882488862407887880581878858718884088087882408808588480881548688296488854298298296480884883125689648896588825689648088965848858815298298529829688735162488828862488488248881624088088488248848862407889058788940890892408908948089512968829688129648882964884883251689689164889648089956886184881885291882918688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179072.mids PN4.CrossLeaf.Archive.CrossStrict2179072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179072.numeric) 161 95) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179328.mids PN4.CrossLeaf.Archive.CrossStrict2179328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179328.numeric) 0 47))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1274 30)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4679
namespace PN4.BankArchive.Chunk4680
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5183822; DFS class starts [2179375, 384280, 28280]; lengths [702, 172, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(0,2560),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206330988708688446241541270041508270075904
private noncomputable def shape : Shape := (BankGlue.unpackShape 1747 0x0713624501881880187881878850187881878801788736888388178873688838845088087885087880187887188824508808188508188018689186788945808850880882964580885088088458858088362450174888748388483887148848583881848388017483884887438836288829848328881748388483887438832688688298438832888501758388583887538836288288298538832888175838838875368883628828829853883268982980173620888288296883268982987362408588058858840885808824088085884858829468865888236408858899364888488173624888288296883268982987362458188518818088458858188245885884858829468865888236458858899364888488450718887288807182488828872184888288507182588828872185868882880712688826348884886882183888712688826348883886882183888245018678897689801689648788961788487889501689675888916788967582882889016728889672408894892489891672882889672458994892399894508802882788850768887880267188897882761889878829465088078878850880788788650738987389807318298938973182989389507887880718298872988132645088088508807897188996458858088485892946886588589326450789789071848897184828895071823998971823998907123998239938897123998239938899645808857088870889458858929564884884688670889973162540188801878818940187881890178873688838818954088078884088071888788245088088508801868968945808850880886254071388485838834888907158388538836288829813885388328889407148388438836288829814838848328889017362588828829688326898298736205848890588920488908929058688932605889965888295889540728889072185888288940724818882889072138836588868818688218388892450768989064871888995067185881889906172888720489908923998994508902889507889027689889129654808840880885488480882956408907889408907889640788907329898940788907298893216540880884088071889896540789907329889940748288990721399399388999615488480885480894089078991584894588589129568864884892956488488648089489)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179328.mids PN4.CrossLeaf.Archive.CrossStrict2179328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179328.numeric) 47 209) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179584.mids PN4.CrossLeaf.Archive.CrossStrict2179584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179584.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179840.mids PN4.CrossLeaf.Archive.CrossStrict2179840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179840.numeric) 0 237)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1304 172)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4680
namespace PN4.BankArchive.Chunk4681
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5185569; DFS class starts [2180077, 384452, 28280]; lengths [270, 8, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(2048,4096),(0,2560),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255743524773462411583459952389404084957184
private noncomputable def shape : Shape := (BankGlue.unpackShape 555 0x450736482882884818288236888873624888288482588832882880742168868868821638886358883886188824188138838868872463888631858818818388648388488246883688688688507213658886883658488588586886318818818823618881886887326518818488581886588825188168868865888236588858688388072163458858088458858834858848588634508808850880788728884580885870888345885808845885878861348848834858848813883488588236148848588185881688658886388188726315488480884508908950890788915488488548840890891348588584883458858089548848089631588485881588588138834885882361588584881848861858818588631888388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2179840.mids PN4.CrossLeaf.Archive.CrossStrict2179840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2179840.numeric) 237 19) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180096.mids PN4.CrossLeaf.Archive.CrossStrict2180096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180096.numeric) 0 251))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1476 8)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4681
namespace PN4.BankArchive.Chunk4682
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5186126; DFS class starts [2180347, 384460, 28280]; lengths [290, 77, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(0,2560),(-4096,0),(-4096,-2048),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754558171023219859481873656353984696090099971745193119477760
private noncomputable def shape : Shape := (BankGlue.unpackShape 733 0x4073456886188288561828828861208882088088218818845188186885168868812968829688342581886882568961889586885482984188291887346582885828856218981896210899189218918954818946298829608983254868946896189958486885482984298298075362148088480881488488214884881848812964888296488836214058748885874888057887318883288857887318883288840587488858748880578873688838857887362888298328881408788075828887582888407887880758887582888214058858805867889586788940588586890586788958678891408808840880878829164088088408808864088087884088088325614884889614088078978940880789758899561888614884878814884885291882916886488875361204889089912089891290899362104587885873883889910487889921408905878899148089929106488488993521608999168892610487899996108991895291892910899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180096.mids PN4.CrossLeaf.Archive.CrossStrict2180096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180096.numeric) 251 5) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180352.mids PN4.CrossLeaf.Archive.CrossStrict2180352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180352.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180608.mids PN4.CrossLeaf.Archive.CrossStrict2180608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180608.numeric) 0 29)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1484 77)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4682
namespace PN4.BankArchive.Chunk4683
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5186860; DFS class starts [2180637, 384537, 28280]; lengths [193, 63, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(0,2560),(-4096,-2048),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445560374583266110538412607917528410763818220679168
private noncomputable def shape : Shape := (BankGlue.unpackShape 511 0x0743612580885882580885882158858818812968829688361250487388848758880478871838818847887183882885088078878825048758884875888047887368829832888478873688298238985078878807488874828882150880486894868950488488048678894867889158088508808812965808858088296508808850880884321658896588961888291883216508807897899650880748897488996158858818588291588586887463210588990189929581892301899930890893620154878848763888288990158788992015848899015889929650189910899058189943265818996189829688236501899017899999361588901899508916889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180608.mids PN4.CrossLeaf.Archive.CrossStrict2180608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180608.numeric) 29 193)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1561 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4683
namespace PN4.BankArchive.Chunk4684
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5187377; DFS class starts [2180830, 384600, 28280]; lengths [577, 116, 83]. -/
def input : Box := [(12288,14336),(7680,8960),(0,1024),(0,1280),(-2048,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248560805547625885332661059494304543015490842624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1551 0x45074358188588531888132888326886882984318883581828858188745388318885318883128826886881829845838853883218882980741326888298326588868829813265808808865888296883265084878804818848a5088084886508808858829658088588412389823689938812365889936888236508808899365888588741362888298362588828829813265808858865888296883265048788488048a48a508804888650880885882956886884231868991838823165889650887088999136888365888588507513628882983624888288298136240880884882488829486883264085878805818858a4088085868964088087884808829468860888532186891881829812364889936888236408808899364888488753126886882648886881298298132640880884886488829486883264058788588058a58a4088058886408807888480882946886088853218689188298231648896408808899316886488818488071362450818788018aa5018aaa45088081878850818788018aa24508808186895081868901868918a458088508808182882946580885808865088087885088088326a450618a96a906a9a506a9aa645072a887a80aa50aaa450828802688826a88506288826a8802a689a2945608788088607389873a980788729885607389873a980788729886073a9389a07298872982981236450880878950878907897a9993645885808848589458858689236450718897a907a9a507a9aa993645788708885708887a94588589457887688857688876088997132645018788187880a18a50a18aa45088018689186895018689188018a18a6450880788788507887880a7a845808850880288288294568860880885608808860788788088326a4506a9648a90aa50aaa64507a872a88aa450288802a826888502a8278880aa29546078880886073a987389807298878846073a987389807298878860a7aa0729829872988231645708897088957088970aa9965407a9728890aa47a9a993164588587088948589654788708884708887a9458858915488486895468868846887608899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180608.mids PN4.CrossLeaf.Archive.CrossStrict2180608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180608.numeric) 222 34) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2180864.mids PN4.CrossLeaf.Archive.CrossStrict2180864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2180864.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181120.mids PN4.CrossLeaf.Archive.CrossStrict2181120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181120.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181376.mids PN4.CrossLeaf.Archive.CrossStrict2181376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181376.numeric) 0 31))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1624 116)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 632 83)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4684
namespace PN4.BankArchive.Chunk4685
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5188928; DFS class starts [2181407, 384716, 28363]; lengths [415, 208, 107]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(0,1280),(-2048,0),(-2048,0),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009359560632216248560805547625885332661059494664836483238621184
private noncomputable def shape : Shape := (BankGlue.unpackShape 1459 0x54074538836288829853688298362188188218882918845832888532888236188993688875438836288829843628882983621089918921898296885482389842389823618999368880753624188188188218818829618883624105848a58a50880aa10aa5088a410885808810587887a8058a58a24108858088105868958a05868958a418810880882964108881088708884188108808852364889936888236417088975889170889708899936148874888488761888875362148891892189189291488932641058a9910a994108991058a9964108991058a99148089929461891891608908995236189993688823641089910789999936418918948189418918940743261588588188618818829168883261504878848a0aa5048a48a0aa1508804868948a508804868948a61508804878848a5088048848a15808858088291650880885808865808858088432618896882982361508808789570889087899936158875888188175888758887436251891895818925818958829658858823651048a9910a995108990148a999365018991048a99518910899561890896108991089942365889936888236501899107899999365189189588568868807236a54106a9a06a9a1aa41aaa9364510aa0aaaa54102688826a880268882a8102a8a02a8a4102a8a02a8a1aa45160738987389807887886703893890887088816073a98a07298872988607a8a07298872988561073a98a70aa08a1072988729880729887298861aa1072982987a29807298298a2364517a97a91aa51aaa9936451708887288817a87a8571aa1887a9541881788788417887889451768887688817688876888571688688188716088963a9997236a4510a990a9a9365410a99aa45102a89910a99510a991a95461073898991078899610a991072988994610a9910729889961a9107aa992365410a991a9a993654170898917a89417a897a9451891788951788995476189189189716889189476189189189716089999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181376.mids PN4.CrossLeaf.Archive.CrossStrict2181376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181376.numeric) 31 225) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181632.mids PN4.CrossLeaf.Archive.CrossStrict2181632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181632.numeric) 0 190))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1740 208)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 715 107)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4685
namespace PN4.BankArchive.Chunk4686
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5190387; DFS class starts [2181822, 384924, 28470]; lengths [146, 142, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,1024),(0,1280),(-2048,0),(-2048,0),(1184,2368),(0,1184)]
private def inputKey : Nat := 31040410953507086140616163902556456065159278712684587540911050715953732022272
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x14506748185884828896748582884828890647182882887123998239938821839989647218882887215885839918388218588895067158239985288239938825818488588967521888214884399399184882518818488581889067124399934894892439993458994589921458994539999148954899967214539999453999914388943589589921458994539999148945899954067584828825848889674858218985848288906752399823993188488258439918858398965721891892189872143993999148992199189940674218882139939931881882481588598481889647258882887253993993581895882539918958890672399354188995418899254139939999539489996724539999345199994518999254139999954189999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181632.mids PN4.CrossLeaf.Archive.CrossStrict2181632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181632.numeric) 190 66) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181888.mids PN4.CrossLeaf.Archive.CrossStrict2181888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181888.numeric) 0 80))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 1948 100) (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 0 42))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4686
namespace PN4.BankArchive.Chunk4687
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5190962; DFS class starts [2181968, 385066, 28470]; lengths [590, 63, 14]. -/
def input : Box := [(12288,14336),(7680,10240),(1024,2048),(0,1280),(-2048,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726431683584601634808788834650955782290348732416
private noncomputable def shape : Shape := (BankGlue.unpackShape 1333 0x6145072481858848824888724858188488248880724188163888635888388481868824818388872418688163888635888388486188824818388850725183881638886348883885818688258183888725368881368883648886885863888258368888072163458858088485884388583886345088088508807887a845808857887088843588588538830887881638886348848848821364888688367488887688818688721634588587885848843885838863457887088857088870a288288548788478870888453883885388320888788631488485881858818488236158858488188168868863888450724588586388848824888725488486388848825888072436888631588588188318818848638882483688887246388863518918958189358858848638882483688885072563888634188188188348818858638882583688887253688688364189189189648189488568863888253883688880726341570888708a857288872a8851708a872a8817a2a87a2a84158708885878851708887881708887208888345188120888288512788828812088827088884518818851881720888872888634188587188874858884388583882367418858188488758489876485885886886388872634510899107a8995107a89917a2a8954189170898941708989170898943518910899518918953128891893120898917089896345818951891895788488458858388236745885818958848589765848858858863888145076888768880267488887882764888878850762581888828872658898288026713883489489188976188982761388348948996188976188985407688876288980762583888828876258388828826888402764838888788276483888878807623548995489938892638898276345899548999658997638898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2181888.mids PN4.CrossLeaf.Archive.CrossStrict2181888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2181888.numeric) 80 176) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182144.mids PN4.CrossLeaf.Archive.CrossStrict2182144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182144.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182400.mids PN4.CrossLeaf.Archive.CrossStrict2182400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182400.numeric) 0 158)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 42 63)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 822 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4687
namespace PN4.BankArchive.Chunk4688
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5192295; DFS class starts [2182558, 385129, 28484]; lengths [72, 70, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(1280,2560),(-2048,0),(-2048,0),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078708527709204726431683591247876199761413384361005849426030592
private noncomputable def shape : Shape := (BankGlue.unpackShape 283 0x2914650738987389807348298938973482989389507887880729887298856073298938973298938907298872988670329188932918890329893298970296892968902982985640738987329898073298938973298938940729887298807298872988467032989329890389389072988729886703297588893295878890329893298907296389929872963899298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182400.mids PN4.CrossLeaf.Archive.CrossStrict2182400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182400.numeric) 158 72)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 105 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4688
namespace PN4.BankArchive.Chunk4689
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5192578; DFS class starts [2182630, 385199, 28484]; lengths [112, 90, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(0,2560),(-2048,0),(-2048,0),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539661111850331351910237573706295067442529579808255118166487040
private noncomputable def shape : Shape := (BankGlue.unpackShape 403 0x2361450723998972399890742399823993889724399399483889570239958388239958388970239931689674899918789239931689675899918758999540723993889725848399588970253993995838825399399583689894702439939948388243993994836898970239936745899997589923993675489999758999993614570888708885708887023888238889547088870828884708288870238882368888915487884788954870888470888915648788488467888670889956487088848788467887886708899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182400.mids PN4.CrossLeaf.Archive.CrossStrict2182400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182400.numeric) 230 26) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182656.mids PN4.CrossLeaf.Archive.CrossStrict2182656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182656.numeric) 0 86))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 175 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4689
namespace PN4.BankArchive.Chunk4690
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5192981; DFS class starts [2182742, 385289, 28484]; lengths [199, 186, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(0,2560),(-2048,0),(-2048,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754333445606047206330988708688446241541990628443765635072
private noncomputable def shape : Shape := (BankGlue.unpackShape 769 0x7362054174583885388326886881895483884288328889175321896881893216089896189189129089953218982983210689996189829189941742361898963888362108991892189189129089942368993882361899936189818991731620548189418918990548848788920458858689904858899129054884688688992316054884878999993610588991089915808999904517248588889172468863189818948688248388895172538836189818958688258388891726310588991058899130890899631891891892361891891896889920451674858848899164728887201899189218989951675288218918925818958899167210459999910489992104899914899999401578826788889905172689889127614899968976898992950614788732989894189172988996140732989890732989329899904172988917298298992365041723998991723995889994017248399483889990172399361899189999993615408908940890723888999145885089995106889914688608999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182656.mids PN4.CrossLeaf.Archive.CrossStrict2182656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182656.numeric) 86 170) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182912.mids PN4.CrossLeaf.Archive.CrossStrict2182912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182912.numeric) 0 29))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 265 186)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4690
namespace PN4.BankArchive.Chunk4691
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5193750; DFS class starts [2182941, 385475, 28484]; lengths [356, 50, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(2048,4096),(0,2560),(-4096,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693255743524773462411583460672976339580514304
private noncomputable def shape : Shape := (BankGlue.unpackShape 811 0x4507243688588365818885868863488848823688588388726348588588485838863884882368888072463188818863158858088158858813883588588643883188848188243883618881886887246318980896310899158890318918996438831891894818924688361898688638885072365188148788480885188148848856188861488488148848863581885818858388236581885885868836888725361891891893610899189610899189365818958858688235688618985818936888072631457088870888570828887026188882638888088450878870288288857028828808870263888826388880881547887088847088870888547887088847088870828881345808857887088854878847887088834508808850880788788548788478870888631458858845885881584885848813488588348858823614858854884881588588165885886588588631888388726314508907889507889072688889915048894089078899314058895089089915089480899631408958891580899134885889236158488914889165885889631898189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2182912.mids PN4.CrossLeaf.Archive.CrossStrict2182912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2182912.numeric) 29 227) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183168.mids PN4.CrossLeaf.Archive.CrossStrict2183168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183168.numeric) 0 129))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 451 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4691
namespace PN4.BankArchive.Chunk4692
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5194561; DFS class starts [2183297, 385525, 28484]; lengths [256, 302, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(0,2560),(-4096,0),(-4096,0),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316865393825066483774966830428166264508514512872323405606912
private noncomputable def shape : Shape := (BankGlue.unpackShape 1115 0x21450764388138823998921399486896188976438832985829892468963999648890764128828812399823993889241868916399963999648188976421888213993991388388964239982139939918895076123995838825399399583889621399539939918588976532981829813298298239938892639996395889076123993489489239934589945899926139939996139589395899761239934895489924399934089945899926139939996139589395899450764582885239982399188926458858399964858897645828851892189189962485839948890764213993991838821399399315885981588588926413993991399399964188139839896742039993882039993018990189924399039994801899950765213993991389388239931498488148849896251939939951881398398976521399913889213999104899996253993995189391899067239931450899954089991450889954099992153999399391589548999762039993140599999045189999926439999614398999145076218889288762889807624818889268987624818889268985076218388892689876218588892689807621388348958938892618388968976213489589348958938892618388968945076248588892689876248889288076243883188188388926488987624838848892689850762538831881883889265889876251891895889265889807623148954899158954899318818892631881889689762314899148993189189926138899689)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183168.mids PN4.CrossLeaf.Archive.CrossStrict2183168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183168.numeric) 129 127) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183424.mids PN4.CrossLeaf.Archive.CrossStrict2183424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183424.numeric) 0 129))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 501 302)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4692
namespace PN4.BankArchive.Chunk4693
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5195676; DFS class starts [2183553, 385827, 28484]; lengths [107, 125, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(2560,5120),(-4096,0),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429406435011830768755194136373382562691564995375104
private noncomputable def shape : Shape := (BankGlue.unpackShape 463 0x1654290734818893897358488938929073158298582989329897352982989329894290734818298934889734188298932989290732916886889329897329168858688932989295407318893897368998073298929873298938940714829848298298746892968929807296183899298729631889929389296504735848298938973295818893298947358298938973529829893298940732948893298973294818993298907329158688584889329897329158688993298950473298938972936899298473689987329892984072963899298729638992980729631889929389729631899929389)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183424.mids PN4.CrossLeaf.Archive.CrossStrict2183424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183424.numeric) 129 107)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 803 125)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4693
namespace PN4.BankArchive.Chunk4694
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5196139; DFS class starts [2183660, 385952, 28484]; lengths [145, 129, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(0,5120),(-4096,0),(-4096,0),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357856766682657392119795685592929498605773457190102476288000
private noncomputable def shape : Shape := (BankGlue.unpackShape 547 0x3216540732984889732985889073296588929588973295868929588940732948188482989732948689429829890723993164899658991589589973296158958992951889996540732958829897329829890732958689295889732958689295889407239934868948897239934868948189907239936158958991589589972399361589991589999615407897890723888972388894072388897238889072368888972368858938895407288978907238889723888940723888972388890723688188897236189818989154088078978940789789950487894878940789789929165408807897894078978907389973899540880884078978995604878948789048848864078978907389973899407897899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183424.mids PN4.CrossLeaf.Archive.CrossStrict2183424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183424.numeric) 236 20) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183680.mids PN4.CrossLeaf.Archive.CrossStrict2183680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183680.numeric) 0 125))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 928 129)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4694
namespace PN4.BankArchive.Chunk4695
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5196687; DFS class starts [2183805, 386081, 28484]; lengths [799, 13, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(0,5120),(-8192,0),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726924854958156135322549719436713535186632544767467520
private noncomputable def shape : Shape := (BankGlue.unpackShape 1623 0x457361450288288028828805287882885288288045288288528788288425885882588588140528828825888052882882588588024588588548848842882588588164052888528880528828852882884052888288025885882588588604528885288288452888258858804528828825885884288258883610548848842882880258858824885881024885884880248858824888160458858848804288288482880654884882488488648824888713642588588250880885088842588825088088088462588820888620588588588250880885883642508808858825087880878850880882408805885884088058884625885882588588625088088508882058858808831624858848824809808826458808804884886488088146288288628820888624808848824808808857361204588588457887885788788054788788488548848820457887885788788547887884788768880457888588458858812054884884588588054884885488488205488488548848788054884885488488160245885885488488254884878845885880245885885488488245885884588588602458858854884882548847887884588588025488488458858825488488548848831602548885488824858858802488588258886204885880488488025884882588816024885882588802588588258886024884882588802588488258887631240578871888576888761888805768887186888576288887621888218888450880880588587882405738887218988576288887263888885072688887263888880721688968887263188188188688288450880880587885788788124058858788507887880788732888845088088508808824507887880788738885078873888073288887321888884058858850880883124058858788507887880788768984058858805885882405788788578876898507887689807689876288980458858845885881240588578885087880788728884058858805885882405885788788507887880728887268988045885884588588316240858850880884088088209588088624085885088088048848820485895848908816240885880488488209588088265088480880588588604888088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183680.mids PN4.CrossLeaf.Archive.CrossStrict2183680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183680.numeric) 125 131) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2183936.mids PN4.CrossLeaf.Archive.CrossStrict2183936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2183936.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2184192.mids PN4.CrossLeaf.Archive.CrossStrict2184192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2184192.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2184448.mids PN4.CrossLeaf.Archive.CrossStrict2184448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2184448.numeric) 0 156))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1057 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4695
namespace PN4.BankArchive.Chunk4696
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5198310; DFS class starts [2184604, 386094, 28484]; lengths [789, 22, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(4096,8192),(0,5120),(-8192,0),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726924854958156135322549719436713535186632545035907072
private noncomputable def shape : Shape := (BankGlue.unpackShape 1621 0x4573610428825885884288258880428825885884588582881042882588848288042882588848288610458858288458858288045885828845885881042882588848588045885828848588361048288488024888288014882881488860148848814885881048880488876314208808820588588058858824058858805788788587884088058858814258808825088088058858842085880882058858788058858813420888205885880884258808825088088088324088058858848088402882882058858808836124088088488204884880881248088088204888088612485880882048858808810248882488802488825888573610245788788578876888458858824587885788738884588588025487884768887688854884882548847887388854884881204588588458858804884882054884885488488058858861054288288248788488548288248788488052488488248788488524888248848810245885884588588254884885880254884885848825848858836102485884882488488025888258881204884880882058880881602588825888025888288602588825888025888288763124507688876888076288887628888507623888887638888076231888821888288762318818882188826888405885878805788788578878824057628888726488888576288887264888885072638886882887263888688807263188188388638882688872631891891896388826888045878857887884588578878812504738887388847887388840738887368888073268888873268882888504884884088078878825047388873288884788738884073888732888807321888288873218982888054884878854884878821340587885878850788788076898768985047887688848788407887880726898872689883405788768985876898507689876898076288987628898504788728884878804728887268988478872689883104588588485880458858845885881054884885488488054884885488488361254088088408808804884882045885885488488048848812508848908820584895848908816250488488408808805885882508804894890588826508804884885088048986088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2184448.mids PN4.CrossLeaf.Archive.CrossStrict2184448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2184448.numeric) 156 100) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2184704.mids PN4.CrossLeaf.Archive.CrossStrict2184704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2184704.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2184960.mids PN4.CrossLeaf.Archive.CrossStrict2184960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2184960.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185216.mids PN4.CrossLeaf.Archive.CrossStrict2185216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185216.numeric) 0 177))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1070 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4696
namespace PN4.BankArchive.Chunk4697
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5199933; DFS class starts [2185393, 386116, 28484]; lengths [397, 231, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,0),(-8192,0),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610583035673121462901785462124756704564988066510889151389696
private noncomputable def shape : Shape := (BankGlue.unpackShape 1255 0x5402936174858840882987429829845882981742982958840588829088742958829085884295088829508889293617458858845885887458858298048858814758808850788788708808847508829802985887508829088058858890293617529488429829829584887529088294880294885298298174295088088529088290884290588588502982982908874295088088529088290880295488488529488429829892936175029882948850880298298750298829088052982985848815704298298488042982984887402982980298298042982984298298750294882980429829389294880529488429829852982948894290361478875808858847088875808858298147588588750880829850880829847088088705885298298508808298936147588588752982985298088745885298298458850880881475829858298750829829088508298290884752980885088298752908802982985029829829088929063175408808298408298954088088408802982987540882908840298298954088088429829088931745029829802982938950298293688902968389293687989450298298029829850298298290688688745029829389029688293688950296882936889029368798929368798954290882908842908829068868893617542982908842908895408802982984029829802982987529408808842908895048848840298298029829871540298293890293688929368894290368893688929036879893687989540293892938902936889293688940293688929368890293687989293687989154029829802938929389429083892903688937889504298293892948389429038938929068389378899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185216.mids PN4.CrossLeaf.Archive.CrossStrict2185216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185216.numeric) 177 79) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185472.mids PN4.CrossLeaf.Archive.CrossStrict2185472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185472.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185728.mids PN4.CrossLeaf.Archive.CrossStrict2185728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185728.numeric) 0 62)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1092 231)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4697
namespace PN4.BankArchive.Chunk4698
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5201189; DFS class starts [2185790, 386347, 28484]; lengths [204, 102, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,-4096),(-8192,0),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734805162418261700087898892001776680188608842362032861765632
private noncomputable def shape : Shape := (BankGlue.unpackShape 611 0x50293147608808860588298058887602958852982980295885829860295885298805298298529829847629088029858860529882980298588762905885880295885298298605298298295880529829852982989293146758805888078878865078878870880298870582985829805829858864075885885878850729829878870298298029884075885887887508802982980582985829892901436758829872982989376508298082982908588629088290858894376085882986298298936705298298529829829085887290588588295088088931467529829850882987508829850882986752908829088502982982908875029829829088502982982908846750882985088298750882985088298765029829829088502948829488290488481896502982982908850298298290889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185728.mids PN4.CrossLeaf.Archive.CrossStrict2185728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185728.numeric) 62 194) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185984.mids PN4.CrossLeaf.Archive.CrossStrict2185984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185984.numeric) 0 10))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1323 102)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4698
namespace PN4.BankArchive.Chunk4699
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5201800; DFS class starts [2185994, 386449, 28484]; lengths [428, 347, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-4096,0),(-8192,0),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734805162418353045334028648342328356836636002091283951673344
private noncomputable def shape : Shape := (BankGlue.unpackShape 1549 0x5029316745029389298290885029389298029389293894029588529829805298298529829874502982938902948829188502938929389290188318890452938929852978829788452938929389529788297389876452903898290838950298298029389293688950429829842982938940293892938929038979389604295882958854298298429829389029458857887885429829829478878892937150462982986298293894682986298298046298293188962935889293798946298293896293892937989506429829842982986482984829806429389293788942934889297938964298293894293892937989106542982984298298542982984297882978865488429829854829842982980564298298429829864298298294788788564884886429829829488929031764502982938902948389294831889502936889293618818890293179879892937918688942950481884818804818848187982950139979879138938994629508808829058857887886529087882907389873898295078873898071888718887640529389294838952934868892934876898950293687989293768968890293796889293796188218889429054838948798543897984798792882950793897932889964295083890873898529038973898290738987328898294508788078874888507887389807288872389889371456029348892931889290148389487981483894879962904389318893481889290418817987981486894689796895602931788798929358718889029791389328892979319896290379182889379182889965402934879892937889029376588968892937586898942903478876898937496994889290379628821888937926818989540297948389297938902979325888929793588942907948238987942882389891650429829738984293892978842907887882907389873898502947188873898294768887389829407188876898072188887268988560294788738982948788029473898738982947887882964073898738980732889873288984072888728880723898872389889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2185984.mids PN4.CrossLeaf.Archive.CrossStrict2185984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2185984.numeric) 10 246) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2186240.mids PN4.CrossLeaf.Archive.CrossStrict2186240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2186240.numeric) 0 182))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1425 347)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4699
namespace PN4.BankArchive.Chunk4700
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5203349; DFS class starts [2186422, 386796, 28484]; lengths [540, 183, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,8192),(5120,10240),(-8192,0),(-8192,0),(-4736,4736),(0,4736)]
private def inputKey : Nat := 37316251728574008816787908133534860629863199203775180367713422545113892020224
private noncomputable def shape : Shape := (BankGlue.unpackShape 1445 0x65042937610488488052988488140588802982980452988529884298298610880881048880588892937610298588048848810295488852984880542982982985488298610880881029858804885889429376104885880298810485885880485885881608808868088929376105885880588588105488482985829805488298582981608805888608808894029736148588480881429858298429829088936148848814884808892973614858848088145885088298458088508808893164884858860880889029763154884088088508804884889314508829850298298290885048298298429829088936158489058881508848088058488582989297361504884884088088508802982981504298298294884290882908850298298290488488931650880885088298608805885889450293716405882980295885884058880529829858860452988529884298588045298829588458858298106488488648848806488488648848892973610485884858804588588584881048588488048588488936018818810880889029731462982986290882908846298298629088290889314680886088082986408808840880829892973164508829850882984508829850298829088645088298508829845088298029858298931645885885088482986048858805885889502973106429588529829842958829588654298298429829854298298294880629458858829548848865298298529829488931064882986588298062982986588298929736105488294885488298052982985829810548829854882980529829858298931605885880298806588298688929073164290858829508808829405885880588588629405885885088088290458858854884889316042985885298298029488295886029588298029588298973165029488294882904884885290488488290488488650294882982904884882905488488584889316502988290885298290882960880889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2186240.mids PN4.CrossLeaf.Archive.CrossStrict2186240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2186240.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2186496.mids PN4.CrossLeaf.Archive.CrossStrict2186496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2186496.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2186752.mids PN4.CrossLeaf.Archive.CrossStrict2186752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2186752.numeric) 0 210)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1772 183)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4700
namespace PN4.BankArchive.Chunk4701
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5204796; DFS class starts [2186962, 386979, 28484]; lengths [262, 85, 0]. -/
def input : Box := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-16384,-12288),(-16384,-8192),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593190573190900732626050036870176727016984596858139233895866368
private noncomputable def shape : Shape := (BankGlue.unpackShape 693 0x670259317649849864928849288749682884962885088816788784987496884968088591678388749834988764984938863498849358882593174968849688749688496881784987498496885913749849688788349786884978805923149768088068884976588508880688688176849849088497680880688813496788788496878834967588588708808849678870888259317496884987496808849688174988749849859314978849768868814984978870259493710688868816088088650888088107887887088608885949137868878688736888360888688259349671881881088788491688678885934917868867888149788496880592317496088088649088088497605888088608808817490688804988749608808849688137496886498874968868834967088088788749608886498498592376491884918861881887618849818688317688688674984987881768887688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2186752.mids PN4.CrossLeaf.Archive.CrossStrict2186752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2186752.numeric) 210 46) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187008.mids PN4.CrossLeaf.Archive.CrossStrict2187008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187008.numeric) 0 216))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 1955 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4701
namespace PN4.BankArchive.Chunk4702
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5205491; DFS class starts [2187224, 387064, 28484]; lengths [794, 116, 0]. -/
def input : Box := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-12288,-8192),(-16384,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798385983394025693059759783776202982049932340958385430528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1819 0x0253176420888205988088420598808820593885980598598640259882880259388598259859840259859825985980259318688859183882593885938876420598808820598598059859840259859825988025978388597818825978859788640259859825985980259318688188591868388259318885931888402593498859491882598598025931784884878688168878488591378883784868878859231878883184878818816748088408802888740880288840288802598598288764028880259882884028880259859828864025988288025985982598598405928859805923188818388592883176428820888420888025888288642588825088850888420588808805231888188288258858876425888250888588452888502788828808864520888288520318883880188820880884502882880885023481881881388483882388318880288288167488480887480884088028887648028884088052888588642088805288828840528885880523881882885288851376482884288208886420888205988088420880882059859805988764884828864828840882088088736428820885984208882059859859088648208884288205988598364205985985982059188591880598598420598598059859820591388783885918378880591885918864028882059880884025988288025918859825985981367482884288258887482088840288820588808867488482887480884088028886734825888482883425888250888508884588208808873428820588588088408802882883452088808852018788188088208808840588802588588258882531764288028884088028828864088028828840288802598598288764028880288288402888025985982886402888025985985984025985982880592388388285981674884887488480887648088480886048880482884883176482884802888642882088088408802888746288088602888058884602888058886025885882880528885881764884886488480887468860880884688608802888513764828842882088864288208884028880259882887684886488480883764288208808840288802598598288640288802598598259859840259882880259388591882598598764808848028886408802888408802888137648288482886482884088028828876848864884808837648208858840880288288642882058880884058880258858852888764858848088648088408805888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187008.mids PN4.CrossLeaf.Archive.CrossStrict2187008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187008.numeric) 216 40) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187264.mids PN4.CrossLeaf.Archive.CrossStrict2187264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187264.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187520.mids PN4.CrossLeaf.Archive.CrossStrict2187520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187520.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187776.mids PN4.CrossLeaf.Archive.CrossStrict2187776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187776.numeric) 0 242))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00188.records PN4.Certificate.Domain.DomainBlock00188.all_ok 2040 8) (Key.domain PN4.Certificate.Domain.DomainBlock00189.records PN4.Certificate.Domain.DomainBlock00189.all_ok 0 108))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4702
namespace PN4.BankArchive.Chunk4703
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5207310; DFS class starts [2188018, 387180, 28484]; lengths [779, 128, 0]. -/
def input : Box := [(8192,16384),(0,5120),(8192,16384),(0,5120),(-12288,-8192),(-16384,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134950489895939908989593864895119519865129816978372976640
private noncomputable def shape : Shape := (BankGlue.unpackShape 1813 0x0523176402598828802593885982598598402598598259859802593184888591838825938859840628828868806592882598598659859876402598598259859802593188859183882593885938840592388188592880592314878848768881848788134888348788488592318788831848884065928859288659828806592388388259738885973888659288259859817640880288804288259859848288046886859848688764059880592885980459288592318881838845982598598046288598625985982598598468865982881376420888205988088420880882059859808846088028886208808802598828876480884088028880648848848688376402598598259882059188591880598598402598598259859820591388348885918388059188591884602598828802598598288602598598259859802591885982598598764028880259882884025988288025918859825985980642882598842882598846886288288231476208880528885880685886887620588850888052388828852888605288828805288858874650288828850288288088650238818828820880885023188188138838823883880288288460588588052888588650288288028880527883882885288817648088408802888468860880887640588805288858840528888052388188288528884068588688605888052888588136472880887258882088874058882058880884088028828864788708887408802888480883647528885088875208808828852088088288745028880885021838882188802882884058858805288288528886475880887258808805888740588805288288258884088058858852317640880598840288802598598598406888065985986887640598805928859840598288025938859388259859804659828865982598598468865982881764880488804888706485984828864884880468868848831764088028884088025988288406888608802888764028880259859859840598598025938859388259859840682886880659825985986598288176488480884808876480288840880288804868848688231746288088602888028884688608808874602888058880652888528828865882884608808860288805888174688680884808874688068288688468806886883174680886288028884688608808874608805888602882880528885288846088088602888058858817468868088480887468860880288840880688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2187776.mids PN4.CrossLeaf.Archive.CrossStrict2187776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2187776.numeric) 242 14) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2188032.mids PN4.CrossLeaf.Archive.CrossStrict2188032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2188032.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2188288.mids PN4.CrossLeaf.Archive.CrossStrict2188288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2188288.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2188544.mids PN4.CrossLeaf.Archive.CrossStrict2188544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2188544.numeric) 0 253))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00189.records PN4.Certificate.Domain.DomainBlock00189.all_ok 108 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4703
