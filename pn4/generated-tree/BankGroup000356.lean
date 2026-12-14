import CrossFrames5081088
import CrossFrames5083136
import CrossFrames5085184
import CrossFrames5087232
import CrossFrames5089280
import DomainBlock00514
import DomainBlock00515
import DomainBlock00516
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData061
namespace PN4.BankArchive.Chunk11392
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12399413; DFS class starts [5082895, 1054165, 62755]; lengths [54, 35, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288455799931944270455320613398210125266770532832586414178304
private noncomputable def shape : Shape := (BankGlue.unpackShape 177 0x670945298298532988329880945288238885326918968828832691896882887094523888238885321798978828832179897882880945231898309882310989830988532109890918921098909832109688909189210989098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5082880.mids PN4.CrossLeaf.Archive.CrossStrict5082880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5082880.numeric) 15 54)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1493 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11392
namespace PN4.BankArchive.Chunk11393
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12399590; DFS class starts [5082949, 1054200, 62755]; lengths [46, 41, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(10240,12288),(8192,10240),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288455799931944270455327259639601097864393403982126514192384
private noncomputable def shape : Shape := (BankGlue.unpackShape 173 0x10679452982938952936989293690889742958829357987989452930889293048788892953067887829829893072986298298298967293894298298729488294588358890967348894588358897348588934588582989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5082880.mids PN4.CrossLeaf.Archive.CrossStrict5082880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5082880.numeric) 69 46)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1528 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11393
namespace PN4.BankArchive.Chunk11394
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12399763; DFS class starts [5082995, 1054241, 62755]; lengths [658, 198, 13]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(10240,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651962354330457482886304438810826824585874725379606855680
private noncomputable def shape : Shape := (BankGlue.unpackShape 1737 0x317069245793418810988019987931098808857931096929809694880199169887931509809856988019984579328887938857932068488688019980268888793208880886295483884882453790888379885379012988807988379058888543883780888483886042569314809848810988693148881885693480888693882569310979482980979488019917988693150987985798801991885693207848878807888027888869320888088245369088836988536901798880698836901888845388853068888308880425341768868088687881760980288860288802588828867809870980981047887698688487880948688317648848088648088480886788784858810786887880985347826888720688882608808808807488486887883720888268488688078688825317069425798858825a79a579a79864298295884258882537988858860425698858852a69a269a698425888253698885880425a388538885a2a3a088425388858825a3a853a83886709485298809458853288828870945885288288094528885321890982882388801769429829588642985298298429588529308892989176488482986483298943893298976838968483893715609804828828860980886509885098861504828828808850988150428823888248880288850948809801769548886548885482988917688685887868853270648519984189518918964884818806418915889415889512308888912889648188418815885880761991896189148897681886188188072619914889688621488982148588918927688681887868832705688868860588805488858870688806858868807268886288258882788824530468861887818868801888306788788688088530716298248886848861248884881248588488483588876818861881880178688788788307658851888618815888786880786888453027888883028888530276886818878688278880278888302788880886709429588529829809425388858852369189836888238838870942538885885231898378882388388094253109898318985309883885231098918930918909823109891893098801769295483798948389642953898295306988938942953078889308892953072986829878893078688899176298293588962934889293485889763488934889634889342985889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5082880.mids PN4.CrossLeaf.Archive.CrossStrict5082880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5082880.numeric) 115 141) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083136.mids PN4.CrossLeaf.Archive.CrossStrict5083136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083136.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083392.mids PN4.CrossLeaf.Archive.CrossStrict5083392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083392.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083648.mids PN4.CrossLeaf.Archive.CrossStrict5083648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083648.numeric) 0 5))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1569 198)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 291 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11394
namespace PN4.BankArchive.Chunk11395
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12401500; DFS class starts [5083653, 1054439, 62768]; lengths [314, 59, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(10240,12288),(8192,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651959361175104229197127957666765339495753093536718798848
private noncomputable def shape : Shape := (BankGlue.unpackShape 745 0x5307619912458798579238887932888485889612458693885692388869230888388548848891245234888188324818880288852310788809688018983180980882310788809788017889831809808845885188218889127648588458858864588583884583885302888830288887685886588485886724858882458858848872458858848824583885309883098848588076219919921458858891488962145885889158892145838853028888302888891485889761288821881886128828821488348881883706219919921547987932888487938891548889126588548848868862588825488858806215469869320888848693889154888921543208880883207189189187881809802786888288432888320788818820888915482188848288961254884885882485885882154388302888848388458853098838815885488807621991992154884889158896215488488915889215438830288884838891548889726188188188612882882135888388188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083648.mids PN4.CrossLeaf.Archive.CrossStrict5083648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083648.numeric) 5 251) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083904.mids PN4.CrossLeaf.Archive.CrossStrict5083904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083904.numeric) 0 63))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1767 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11395
namespace PN4.BankArchive.Chunk11396
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12402245; DFS class starts [5083967, 1054498, 62768]; lengths [335, 11, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651959361175103532298840503584792128725625210318394247168
private noncomputable def shape : Shape := (BankGlue.unpackShape 691 0x2453016478878288748288482588867848874884858816788782886878801687886878818830167488482887482884823888678488748848288617887887188128880178688786881885301672948824588358884858872438835888483882453883883506888068885884588358886748329884588358887435888328884538832888325885882886127987887838817288234888873883288801678389729829867887838916886883071629588245885885886298234888358886124388358884858842882388812435888350788885884588538882348588488438835888716298288688612888123888328880176886829876886881788788453012687886886788782881288688012886888307128868861881288812886880786881885301267887848868788678288728824888126888268880718812888188301276886858878688726888628825888126888786880718868188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5083904.mids PN4.CrossLeaf.Archive.CrossStrict5083904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5083904.numeric) 63 193) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084160.mids PN4.CrossLeaf.Archive.CrossStrict5084160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084160.numeric) 0 142))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1826 11)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11396
namespace PN4.BankArchive.Chunk11397
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12402936; DFS class starts [5084302, 1054509, 62768]; lengths [70, 96, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016194023328706664051175072726222273018053071093121024
private noncomputable def shape : Shape := (BankGlue.unpackShape 331 0x6709529436988369189842931898293697988095423691891893691898236910989189369109896984236918918936918982316909891893690986987092543179098918931790989189431790989189317909891894531798983791898537910989798379098798094523160987098098910989310968890982310968891098930916889098523109678878891098930916878890982310978688910989309718916889098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084160.mids PN4.CrossLeaf.Archive.CrossStrict5084160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084160.numeric) 142 70)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1837 96)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11397
namespace PN4.BankArchive.Chunk11398
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12403267; DFS class starts [5084372, 1054605, 62768]; lengths [73, 89, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(8192,12288),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016194023328706677343657854671417518760352151293149184
private noncomputable def shape : Shape := (BankGlue.unpackShape 323 0x10769295437908893790199894379088937901998965429306919989293069199698942930691998929306978199698929543071896189189786889307169298961298912989768868894307189618918978688930712989612989129897688688976429588295882945885838964529829829583892945389308895308893078889709642958829588429588295886092945885880945293892938929538930989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084160.mids PN4.CrossLeaf.Archive.CrossStrict5084160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084160.numeric) 212 44) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084416.mids PN4.CrossLeaf.Archive.CrossStrict5084416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084416.numeric) 0 29))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 1933 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11398
namespace PN4.BankArchive.Chunk11399
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12403590; DFS class starts [5084445, 1054694, 62768]; lengths [462, 364, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(8192,12288),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038795702761795433256274129337903701838657478475776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1651 0x3176092954379088088379188798905243791096929869098791098098379109692986950989790199169868847932109868818801998793265088905898109868802688199288925437901298818879088379012985892987901888954379018887983790188879088960524369179095887909869109809836917950929897950989691097980978843697198109809869019978836972508891980521998912888690728851999788925436901798880698836901798798188069188895436901888088306912888691880698890524317609298054828828825885886054828828825885880542882318888248882548885488867095880954888709548880954828848817069548886829860548885880548298298529887096886098095883716509298905247938894899524894899650929895092489489961502469388948924894899509248948991502435178889108889435788989243088894388995092489489901769529489965294899529489997165895298968589165298952989658953899437621098098188210880981886012889218880125888912588828870619918968806128891288961881883762051999188109858902514899918921589818860521489918991258982589805214899189925148948991589807625891992158991896215899189251489991589972681881886128882188188925430617828878871288812588858867818871881880718868188788307612985891258985288961258985288915248989528897618812888618812885890716886886188129887868895430712888618818816887880786887883071268882881268886828812788878688071881288818897650929437988379989095243179891893791098918943791898379098798960952436918969836910989189436918983690986989095243109788910989310978688910989437109896098098098309718918909891706952943790889379019989964295892958942953899295890652943069199893069788698995294307189681897868893076199189618912989718868899645293899295389942953088992953078889970964529895298945298952989609452989529890945293899529309899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084416.mids PN4.CrossLeaf.Archive.CrossStrict5084416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084416.numeric) 29 227) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084672.mids PN4.CrossLeaf.Archive.CrossStrict5084672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084672.numeric) 0 235))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00514.records PN4.Certificate.Domain.DomainBlock00514.all_ok 2022 26) (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 0 338))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11399
namespace PN4.BankArchive.Chunk11400
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12405245; DFS class starts [5084907, 1055058, 62768]; lengths [62, 112, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673519306767712355442907314325647822937177467493710725763842048
private noncomputable def shape : Shape := (BankGlue.unpackShape 347 0x60942953697909808837990989024537916909294996909429929399791096929809683893791690929548996909549997910969298096849994537906219919921991992691488916986987906199219919926881887930621991992199199261981589589169868806219982199199268818892453790169298693981698698079168887983790129698695991298698790169888945379026818818828807988379021688818828879028889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084672.mids PN4.CrossLeaf.Archive.CrossStrict5084672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084672.numeric) 235 21) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084928.mids PN4.CrossLeaf.Archive.CrossStrict5084928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084928.numeric) 0 41))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 338 112)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11400
namespace PN4.BankArchive.Chunk11401
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12405593; DFS class starts [5084969, 1055170, 62768]; lengths [65, 97, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,-2368),(-2368,0)]
private def inputKey : Nat := 28948400185707456726540895988650658259205291189432615813920013169633381072896
private noncomputable def shape : Shape := (BankGlue.unpackShape 323 0x02456931790929548849879095298299109792980978836917909294997909548996910979298097838994569307219919921991997219819821488588188071992199199728821888693720199919099021991992159948918807219919921991997288218889245369017929879298129879806917888698369017929879489129879806917888698945369012887881880697888369012798879818806978889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084928.mids PN4.CrossLeaf.Archive.CrossStrict5084928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084928.numeric) 41 65)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 450 97)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11401
namespace PN4.BankArchive.Chunk11402
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12405922; DFS class starts [5085034, 1055267, 62768]; lengths [154, 136, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-2368,-1184),(-2368,0)]
private def inputKey : Nat := 28948400186194540939488722943512072200348515819011073774556573052163212722176
private noncomputable def shape : Shape := (BankGlue.unpackShape 579 0x170929453883698853883698802546931097929588790958694881097958809788693109792969588790958694880199179298788469310979296949879096943983980199179329897886937910929489094693989019917932989788546930271995819978199278588188027819982886932071991997818807819978802781998288469320719919978188079199188027819978828869320748941999781880781997880271991997882788825346901792987981886907912988798469018886907888346901792987981886907912983987984069188806918885436802888836802888843680288883680278888088709452938829388293588809352469189691098946809868098241690989169098946809868098524884884288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5084928.mids PN4.CrossLeaf.Archive.CrossStrict5084928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5084928.numeric) 106 150) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085184.mids PN4.CrossLeaf.Archive.CrossStrict5085184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085184.numeric) 0 4))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 547 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11402
namespace PN4.BankArchive.Chunk11403
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12406502; DFS class starts [5085188, 1055403, 62768]; lengths [128, 145, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(-2368,-1184)]
private def inputKey : Nat := 26856453261984010674317630388940351937220427712462267409556977194800802447360
private noncomputable def shape : Shape := (BankGlue.unpackShape 545 0x10245793169092959869095879398109693298909688793109692979489690979398019916932989688579316909295886909458879810969329890968879316909294799969094793989019916932999688457932061995199199681880681991880268199688288793206199199681880681991880268199688288579306219982199199268198688062199821998268887932061991996499188061991996880261991996882688823457906912988698790169298698188579069129886987901692986948969845079188807918885079188807918884530782888837802888835079288878026888858088093425179098917989578098790982517989179098957809878098425885882588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085184.mids PN4.CrossLeaf.Archive.CrossStrict5085184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085184.numeric) 4 128)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 683 145)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11403
namespace PN4.BankArchive.Chunk11404
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12407050; DFS class starts [5085316, 1055548, 62768]; lengths [261, 224, 128]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(8192,10240),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626901771515565830491202886232740758603971130895560643461120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1225 0x54361079524aa469a69aa729548848388254369883a84aa5483884368a83a8709548388432988329880954328883288843682886883269a6809868288710524aa479a79aa254379883a84aa5483884379a83a80954328883288834218978821a978098428828810a2a543a8aa09543218909828832a09821898432a0982a0983a2a0980167954298293893294698a97529483892934798a95294308893a93a9916732989352982989732958893295848896735889358897358893548848098936710929548843888095438838843298832988102a54a69aa254a3a8a543883884a3a80953248848848843269a680982883269868828871052a4a79aa254a3a8a543883884a3a8095432888328884321a97809828832798828810a2a54aaa095342a09821a909842189828834a2a09842a0982a098016792953488934aa973529488294aa929534aa93a9916732989329588973295889329580a8976389358488963584889354884098894310769aa76293478069887969a48823a4aa437588a078883a0a8624aa436588a068883a0a8a670934295882978698429829809342169a96858821a96588098421698909821a9098709342179a97809821a975890984218909821a909809342a095189189a421a9098092a801769293479aa96329469aa93a99176329893290488896329048889329048a8976309893098963488930948893761092943589088909432978688298910a2a43a0a89094321a975895a921a90989601a912a43a0a894321a965895a921a909890a1a43a092a58990176943a9962943a99a9176329893294899632948993294a9976348993409899634098993409899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085184.mids PN4.CrossLeaf.Archive.CrossStrict5085184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085184.numeric) 132 124) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085440.mids PN4.CrossLeaf.Archive.CrossStrict5085440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085440.numeric) 0 137))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 828 224)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 304 128)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11404
namespace PN4.BankArchive.Chunk11405
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12408275; DFS class starts [5085577, 1055772, 62896]; lengths [401, 158, 35]. -/
def input : Box := [(0,1024),(0,1280),(1024,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626901771515565830491202886232741996562899882207314123440128
private noncomputable def shape : Shape := (BankGlue.unpackShape 1187 0x543206751991995148692889146923888692a8975148792889147923888279a79895412358888912a3889142a31888a967518818851488814884887154884885834888154808840288803a885488438830988067199158488971584889154884821888961788788718815885880267199158348889715834888915483883408802888488967199189718915889267818873188835818887688688306271991546986984692a8692a897199158488927154792887984792a8792a895142a38823a88914aa97158488915248884288892671588588154884885848871548848854884881540888403a88038885348884309883886718818871881588588062719915834888978189271583488891534888340a808848897189158892678188718813883886788788432076199147925aa588792a58896146925aa588692a5889142a53a0883a088a9761048883488814328880328888348788098610432888328883488834809848810432a82883a28834828883409809809807619912487988961248889124588518818848897168868861881208883488802761991347987908889613408808889134025888802a828848088976199189618913248888927683188863188831088887688688320764199941579a999641695a99914a99674108889140328888943680988971405898943589891403a2a832888943095890989076199142589899614258989914251889899761881489489618489148943889027619914358989961436908889914305a9589088997619914899614899143889927618831888631888314894898768868188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085440.mids PN4.CrossLeaf.Archive.CrossStrict5085440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085440.numeric) 137 119) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085696.mids PN4.CrossLeaf.Archive.CrossStrict5085696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085696.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085952.mids PN4.CrossLeaf.Archive.CrossStrict5085952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085952.numeric) 0 26)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1052 158)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 432 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11405
namespace PN4.BankArchive.Chunk11406
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12409462; DFS class starts [5085978, 1055930, 62931]; lengths [365, 40, 17]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626901771515565830491202886232741996544010416275835609695232
private noncomputable def shape : Shape := (BankGlue.unpackShape 843 0x235406712958858388125488348885838853883488871253883488858388352882885881253488834aa0a854883488835482884288288584886718812888712888123888388067129835888123584885883588835288288288712358488588358883528848858812354884aa580a835804888088352488824884882588867188128887128881238883884061729388234069880698808830488887329883248808808871230479879a80883048888324880880881230a48a04888304588a80883240188801a8804858880288867188128887128881238883880761294893489812340a8948934898342889489612340a89489438893428894891234a94a9340a890489834201a880589894028889761881288861288812388832888540167887832989687881880167887832989768868878688401768868329897868818801768389638932989768868816888354026781887188158858816886882687888026781887188108838861887882688840276818861881038883881788788278688802671881887188104898348981788786882687888540268888026888840278888027868888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5085952.mids PN4.CrossLeaf.Archive.CrossStrict5085952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5085952.numeric) 26 230) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086208.mids PN4.CrossLeaf.Archive.CrossStrict5086208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086208.numeric) 0 135))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1210 40)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 467 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11406
namespace PN4.BankArchive.Chunk11407
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12410305; DFS class starts [5086343, 1055970, 62948]; lengths [24, 29, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626901771515565830491202886232741996544010776569303357472768
private noncomputable def shape : Shape := (BankGlue.unpackShape 105 0x093254109688910978894109788910978895409168890917889409178890917889254109891098941098910989450980985098098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086208.mids PN4.CrossLeaf.Archive.CrossStrict5086208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086208.numeric) 135 24)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1250 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11407
namespace PN4.BankArchive.Chunk11408
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12410410; DFS class starts [5086367, 1055999, 62948]; lengths [62, 52, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(12288,14336),(8192,10240),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288455799931989943078392137809876936188406983846752059146240
private noncomputable def shape : Shape := (BankGlue.unpackShape 227 0x01769293457902988790885790688879029889629354690886907888469078886907888929354072986298298298076829862982987829840729862982982980762982986298298298991762934889293488962934889293458805888976348893458829896345882989345298298295889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086208.mids PN4.CrossLeaf.Archive.CrossStrict5086208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086208.numeric) 159 62)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1279 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11408
namespace PN4.BankArchive.Chunk11409
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12410637; DFS class starts [5086429, 1056051, 62948]; lengths [319, 266, 21]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(10240,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651962354376130105951182609086665148599454590005151809536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1211 0x3716092954379889902547931096929588096957988019916986989954793206588519986880688802688828899254379012986981880798899543780288889960945293889909542317989837809889916025469317909295997909569398801991793897889954693207588598781880781997880278199788288992543690179298798188069188899543069288889905243710695a2a794a9629534898825a379a7985378a07888378489860953294892982980953279489489218982379883886105a2a469a925a34698948953408890489834898095324189948921894893218948928810a2a5a34a90489809532a4098921a9489321a94892189098017695293794899293896529346989929348995293a92934a9991762982938963295889329508889763893588963588935098899432706519919951794288991794899615885885138838818806514692388899148995142a318889914238889961504898853888150438893880288853489838807619915889615889152489889716886886188158858802761991538889615348988915348983489897681896189158892768388638835888786889925340761298358881253088885885328888612530489888588352888812530a8830489885304898883520489882885887618818861881288894017688683298978688788995430276818861881588871881882788802788889960954321698968098288990953421097889091899421098909899017695294379088999629543069889995293407298296887889999176295892953899629358992935489997634899354899963458999354298999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086208.mids PN4.CrossLeaf.Archive.CrossStrict5086208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086208.numeric) 221 35) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086464.mids PN4.CrossLeaf.Archive.CrossStrict5086464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086464.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086720.mids PN4.CrossLeaf.Archive.CrossStrict5086720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086720.numeric) 0 28)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1331 266)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 484 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11409
namespace PN4.BankArchive.Chunk11410
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12411848; DFS class starts [5086748, 1056317, 62969]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(8192,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651959361266449475326884298215966069665410199280848748544
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1597 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11410
namespace PN4.BankArchive.Chunk11411
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12411849; DFS class starts [5086748, 1056318, 62969]; lengths [367, 146, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(12288,16384),(8192,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651959361266448778428596844136468814531716802526511644672
private noncomputable def shape : Shape := (BankGlue.unpackShape 1025 0x45306721991992154693208880886932088808846923019988388692301998088388914588582889721457932019988088793201998808857932019988088792301998088388914588582889215423016878891688687880178891883108809801898230168788916886880678878189188310880980189842301786889178878688017889188310880980189823017698688917887868801788918831088098018989145218388821838885218388821838889267145885884588588145388388538838845838853883887145388388538838843588835888145302188888302188888530218888830218888835409809840980984588588176848864884588588764884886458884588358880762199199213458858848891488962145388388358889148892135402788880278888402788880278888458858891458858897621888213888188621388388188213488834888188370621991992154793208882889991548999261548995489915438899548991658958965895489906215469231888388999154899921542301786889178878807189189188310880980189899915421838889992615438899543889915430218888899543098899165895489965489954899076219919921543889991589962154388999154899921543027888889991548999726188158958916886886215893881882153889358981889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086720.mids PN4.CrossLeaf.Archive.CrossStrict5086720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086720.numeric) 28 228) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086976.mids PN4.CrossLeaf.Archive.CrossStrict5086976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086976.numeric) 0 139))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1598 146)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11411
namespace PN4.BankArchive.Chunk11412
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12412874; DFS class starts [5087115, 1056464, 62969]; lengths [249, 52, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610288651959361266448778428596844136468776752784939569484154880
private noncomputable def shape : Shape := (BankGlue.unpackShape 601 0x2453067129488293488812354884884883458858883258488488288712345885808848834858883248588488288123540687888068788840687888068788845880588834588580884883245885808845885882488488671298388128832888712388832888123488883288801768298629829876886838916878878830716295489925348989548996429895324898896125348989548993524898948912534078889489953489893524894899528897126938868863883288861238883288812358983883288801762982986298298768868348991788788945302671881488388713883881348883488816878876886882168878818788072688826881882883027168589685896158958915489953889176886887688685892178688786881878807268882688188278889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5086976.mids PN4.CrossLeaf.Archive.CrossStrict5086976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5086976.numeric) 139 117) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087232.mids PN4.CrossLeaf.Archive.CrossStrict5087232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087232.numeric) 0 132))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1744 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11412
namespace PN4.BankArchive.Chunk11413
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12413475; DFS class starts [5087364, 1056516, 62969]; lengths [39, 68, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016194114673952793807515624402870300177782322183028736
private noncomputable def shape : Shape := (BankGlue.unpackShape 213 0x760942953697988379698890945231790989179893791098979098231790989179893790987989609425316909891698931690989169895369091896909836909189098909452310976886889109893097189168890918923109768868388910989309718916889091899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087232.mids PN4.CrossLeaf.Archive.CrossStrict5087232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087232.numeric) 132 39)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1796 68)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11413
namespace PN4.BankArchive.Chunk11414
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12413688; DFS class starts [5087403, 1056584, 62969]; lengths [38, 79, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(12288,16384),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016194114673952807099998406348065545920081402383056896
private noncomputable def shape : Shape := (BankGlue.unpackShape 233 0x10769429537901998937901998996429530697199199698930697199199698994295307619912989612989129897688682989307619929189612989291897688682989976429588942953898964295389389929453078889307888997609452982989094529829890964295889429530989309899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087232.mids PN4.CrossLeaf.Archive.CrossStrict5087232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087232.numeric) 171 38)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1864 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11414
namespace PN4.BankArchive.Chunk11415
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12413921; DFS class starts [5087441, 1056663, 62969]; lengths [0, 1, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(12288,16384),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038887048007925189596825805985930861567908568383488
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1943 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11415
namespace PN4.BankArchive.Chunk11416
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12413924; DFS class starts [5087441, 1056664, 62969]; lengths [519, 143, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,12288),(8192,12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611760016194023328706677343455035527216717061359692700205056
private noncomputable def shape : Shape := (BankGlue.unpackShape 1323 0x310769254791388309883791209880987901998479318098188793109809801991884513883881798793885138837988318790981879862456910983098836910980980691996985693109809801991883691098092880691991884510986909810986938851098369809810983690980982541302786888278880782888309278880978831207698684887868807888092768868588788012786887889127888782884312708806888088709809688017828891288788312076986858878688078878809726888268880127698688788912788878288451388309809813088088309809851038883092880981032888388309288098762453198831888531888318884518838853883882453188831888531808883187980884538831888538831888624531888301888853180880883180880884518818851881882453108802888088310880688801888531028880278888018883102788880278888018884518388183885183881838876094253883885388388253698837988538838809425379883788853798837888253780988378098853098837809886092453698836888536809883680988453698836888536809883098809245309189098309688098530918909830978189098453098098309809853091890983091890980716924537988379885379088837908884531888379885388388916425306988830698885038880319988253069199808830697888088503888031998824530178898088307818918807888530178891880788830718912889188078884531809808831809808853018980883018980889716425885882588588425885882588588645288288258858842588588258858816425885882588588425388388588253883885886425885882588588425838858825388388588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087232.mids PN4.CrossLeaf.Archive.CrossStrict5087232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087232.numeric) 209 47) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087488.mids PN4.CrossLeaf.Archive.CrossStrict5087488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087488.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087744.mids PN4.CrossLeaf.Archive.CrossStrict5087744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087744.numeric) 0 216)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00515.records PN4.Certificate.Domain.DomainBlock00515.all_ok 1944 104) (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 0 39))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11416
namespace PN4.BankArchive.Chunk11417
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12415247; DFS class starts [5087960, 1056807, 62969]; lengths [261, 107, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,12288),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038795702761795433256279081173618707085671398391808
private noncomputable def shape : Shape := (BankGlue.unpackShape 735 0x371609254379883188894538895890524793188188793128868801998479388793188892543798837918889453889538896509243883884388388950942378883882378883788891605243691798869078883691279887886901991884169388693881698693889254306988831808808894518895188902543712088868812688868098701891880168891883127069880688688078887628809860980928807128891268889178878895413288088378688098132088808830968809892543107888078880188831028880788801888945318818895318889609524388368098843883688890952430978809830978809843098098309189098971069542379883882379883889645288925898452889258958909645288952889452889528891065243069888306988088430888308889254307818978807888307189189188078889543018980883018980889645288925895894253889589253889589609452889528890945238889253889589)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5087744.mids PN4.CrossLeaf.Archive.CrossStrict5087744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5087744.numeric) 216 40) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088000.mids PN4.CrossLeaf.Archive.CrossStrict5088000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088000.numeric) 0 221))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 39 107)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11417
namespace PN4.BankArchive.Chunk11418
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12415982; DFS class starts [5088221, 1056914, 62969]; lengths [298, 131, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(12288,16384),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052576341500546836634537683015750618304222792269824
private noncomputable def shape : Shape := (BankGlue.unpackShape 857 0x53710692453791209880928879019918879312098809288019918894531879098188318790987918896245308883188894588924530188883791888945388388960942536988379985388388909425378098837809885309883788891062456931098092880199188693120988728809801991889451098369098098109869309889245312076986848876886880786887880927688684887868801276986887889127888782883120769589658958976886880786887880927688685897868801276986858978891278887288288945103288838830928809810238883883092788809896245301888088318069880889451881889245301288278881880188831027888802788880188894531888318889609425368098098368098098536809883098890924530978189098309781890989453091890983091890989076199124530798883790888945388388996142530697888088306978880885038880388899124530718912889188078883071891288918807888945031898803189838899716425888924588948964258889425888916425885889245388388945889642588588942538838858899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088000.mids PN4.CrossLeaf.Archive.CrossStrict5088000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088000.numeric) 221 35) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088256.mids PN4.CrossLeaf.Archive.CrossStrict5088256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088512.mids PN4.CrossLeaf.Archive.CrossStrict5088512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088512.numeric) 0 7)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 146 131)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11418
namespace PN4.BankArchive.Chunk11419
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12416844; DFS class starts [5088519, 1057045, 62969]; lengths [145, 143, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592724162426723569501166519933757241863127633136238993587847168
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x17042536910974858897480989691097890983691709488970989691097890985693704819918801991980719987886937019918801998071998788253691097429829588970945885889691097488909788369170929488970948588969109729890978856930719919971248882881980719919971888369702199199128828802199199198690719919971888245369071889789690883690718897896908853690712984889718896901888369071298488971889069788845369078880883690788808853690718818818806988306971881886918806988092945937898530698883708898709452369189836909882369189698369098852369109896983690986982369109896918936909869809429538838852936909882936988)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088512.mids PN4.CrossLeaf.Archive.CrossStrict5088512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088512.numeric) 7 145)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 277 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11419
namespace PN4.BankArchive.Chunk11420
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12417424; DFS class starts [5088664, 1057188, 62969]; lengths [195, 46, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(8192,10240),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614380388714097166827947909366532269343414207660032
private noncomputable def shape : Shape := (BankGlue.unpackShape 481 0x5361740588588052882693888258858809482984709809870958809588741058288588095881052483188848823481788848188483788825388348885838809528828841058858809810258738895882588588095828861074858298974888097880174588529829845885829891748588482987488488316704258882569388698588428825888094829874025885882588802534816888481883481688818853488838825308883885388804258882573889789588428825885886740980928809482987409288092588588409809258886107429829897488809788107429829588429829874829848298709488098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088512.mids PN4.CrossLeaf.Archive.CrossStrict5088512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088512.numeric) 152 104) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088768.mids PN4.CrossLeaf.Archive.CrossStrict5088768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088768.numeric) 0 91))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 420 46)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11420
namespace PN4.BankArchive.Chunk11421
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12417908; DFS class starts [5088859, 1057234, 62969]; lengths [107, 47, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462844657005196717356685248554689294693719450591925547661541376
private noncomputable def shape : Shape := (BankGlue.unpackShape 307 0x1704256934817898480886934188109881098856934888693480880882569310974858894098097890199178986931097482989709488901991789856930274888788278880788869307248199824888278880728888425369883690888583882536907188986983690718898690885368088836802888809294588538838870945288238885236988368882369189836888094529829829588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088768.mids PN4.CrossLeaf.Archive.CrossStrict5088768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088768.numeric) 91 107)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 466 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11421
namespace PN4.BankArchive.Chunk11422
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12418215; DFS class starts [5088966, 1057281, 62969]; lengths [703, 179, 31]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(-1184,0),(0,2368)]
private def inputKey : Nat := 33132357877230539625712536883025251944860207516646620200866977810515713081344
private noncomputable def shape : Shape := (BankGlue.unpackShape 1825 0x710425346188718886710888188710588858810888401898016878896878834617888710888188617028880987098871025888288098102888098410688868801678972988961881788853478872688688268880487688848834726888288726088088068882068880880478876882887488825364710582885880980199188710526938882a69388528823698880958328880199129858874105288248a858288095881052a48aa523088882a30a88095288321898288410582885880958810527388982a738895288237898809582880167458852982989745829852982930889458852982989617485884887881748583298948588748389488361704256986985882a569a69a4258882369a58835888094298293887094358883269588688288094832988710425aa548a48aa4253883885882a35aa05888409325888588093251a9a50980982588588014257897895882a57a97a991425888235aa5883588842883258858828801674298329588997429358892935aa9429829358899617483298948874888174329893298948298748309894885326074858189485887485884887045885189123888948581880485818948588076481894818964884818976488481886880762481898245881588948862488824818987268488688268883270641891569869894158891523a08838823a83889648158884188105888358880648199418917588996481884818807648189418912588896199189761881886818807624818948824189135888948189264819948189684882768488688768882453048687884880488830468867887188868788068488853067418812888481887415888125888588418812888674888748188488061887188868830671482388848388148298488714288230588883884388328881248388488483886718887128881880617888713898188688453048288883027888808853027684886887688827888027888830276848188684887688827888027888809452310989830988231098983098852310989189309189098321096889091892109890980142573486918848088973469869188048688895734888973248880889257369401991880199129880199681889736901991482984880619919968188957320684886880688802688889732068488688068880268882889912453789837088985370694888907898370694818889078984538838853708888370288888452882388388253178998371899853788837888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5088768.mids PN4.CrossLeaf.Archive.CrossStrict5088768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5088768.numeric) 198 58) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089024.mids PN4.CrossLeaf.Archive.CrossStrict5089024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089024.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089280.mids PN4.CrossLeaf.Archive.CrossStrict5089280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089280.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089536.mids PN4.CrossLeaf.Archive.CrossStrict5089536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089536.numeric) 0 133))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 513 179)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 505 31)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11422
namespace PN4.BankArchive.Chunk11423
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12420040; DFS class starts [5089669, 1057460, 63000]; lengths [50, 40, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(10240,12288),(8192,10240),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193624082185195227563292176680160556133301002720136507965440
private noncomputable def shape : Shape := (BankGlue.unpackShape 179 0x01674529829389295369893690889974529308892930788892953067887298878893076298298682987889429583892953789937088999167429829842982987429588293588929488674835889488734588582989458835889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089536.mids PN4.CrossLeaf.Archive.CrossStrict5089536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089536.numeric) 133 50)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 692 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11423
