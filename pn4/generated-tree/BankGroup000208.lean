import CrossFrames3035136
import CrossFrames3037184
import CrossFrames3039232
import CrossFrames3041280
import CrossFrames3043328
import CrossFrames3045376
import DomainBlock00282
import DomainBlock00283
import DomainBlock00284
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData034
namespace PN4.BankArchive.Chunk6656
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7301405; DFS class starts [3037153, 578438, 35162]; lengths [712, 138, 0]. -/
def input : Box := [(0,4096),(0,2560),(10240,12288),(5120,7680),(-4096,0),(0,4096),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056037263339272480384140437847326962308757298418064330395238400
private noncomputable def shape : Shape := (BankGlue.unpackShape 1699 0x5074312609896790989267985886794885798812609794889609794588588926790985798798679094885790987909831796209809598979628598285981796209598095999796259859098592849943162078848847088088078588788270980887095884088588647288288278870980987285885488816720485884880458853818838188458858840285882882058858805384818838188538887209588509488098540288820880386898408828088647280980982709809870958809588752488480982848854098280984828831627058885088088705488488588504838848804884882507988088507948878488079878862758854888570984098098709809852788097882878816257048388488043883828188483880748848388784885704381287982883798791286898438088387908804312888126886488488286883128688288126886578885886285882884380188830880628188868807438618883861888436886188588368865188887438838688438688638885207948878488079463818896381889748946886892079878807948878488627509809850948809857094880941891388909748848852709809809748948827887098098743102868868802868868801628794882858862848828588168868836791088088017987987986790128598288188017959879598795984316048288488078886048880788810647882788788728588485886487887880647887887488488648878836102588578882858802858828810528885880528888601257887885748848878488257888578488788125885788852888015287848828852878828815885887041632588509885209809798209809896328588528790982879835885287988613795288879520980982848835288857928488798195387983884631088088105288880588831881088588631079888015798858818835885018888046137285088852848887520880488828088540882808848837588588572848848288788135788857280984887883578885788861352088078882808852078878807488488748848820880788835287882885278098097882878815328088208807988387885328828788388461307888075888837880788813807888387886310588805888105288885028888318851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3036928.mids PN4.CrossLeaf.Archive.CrossStrict3036928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3036928.numeric) 225 31) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037184.mids PN4.CrossLeaf.Archive.CrossStrict3037184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037184.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037440.mids PN4.CrossLeaf.Archive.CrossStrict3037440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037440.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037696.mids PN4.CrossLeaf.Archive.CrossStrict3037696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037696.numeric) 0 169))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 902 138)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6656
namespace PN4.BankArchive.Chunk6657
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7303105; DFS class starts [3037865, 578576, 35162]; lengths [189, 237, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(-4096,0),(0,4096),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841944810090790721153094971657941942788221933265026787626205184
private noncomputable def shape : Shape := (BankGlue.unpackShape 851 0x52041329679098993296794885798891329679590989936297959829795989432901688688688936297910888297901888904136209794598588097945909859389962909799936279094987909925799790995799790996297909458895297992991796325909489095949929409596999979632594099959499294590999593248949942999401362794887948598258857988629794859852979829798362498487985297987986297948852997983162882886488798164885886488798679013259859489295949932859829931598815988793015928859859801594895981598920461329579879893295889193588961379295488893792989195389389463108889318896379188935889046135209798097948827980979852909799792909935279098097982879852979098792981953287987929838861795324098098409809842909689290983428828842909829879532488409984290992909832884885197934884881979846310528888057988810529798798588057988831058885088815088850888635079128887981798798795014884881881088853108887918838798)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037696.mids PN4.CrossLeaf.Archive.CrossStrict3037696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037696.numeric) 169 87) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037952.mids PN4.CrossLeaf.Archive.CrossStrict3037952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037952.numeric) 0 102))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1040 237)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6657
namespace PN4.BankArchive.Chunk6658
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7303959; DFS class starts [3038054, 578813, 35162]; lengths [56, 22, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(7680,10240),(-4096,0),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614741276429066706563024531035259094396608186433536
private noncomputable def shape : Shape := (BankGlue.unpackShape 155 0x41362970485884884088058882970958840885088893296478870980987588485889316297504884880488850483894880488488295079488788079886297509809854809809829570980987889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037952.mids PN4.CrossLeaf.Archive.CrossStrict3037952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037952.numeric) 102 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1277 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6658
namespace PN4.BankArchive.Chunk6659
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7304115; DFS class starts [3038110, 578835, 35162]; lengths [314, 128, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-4096,-2048),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614695604502900115846833141802094213175750898499584
private noncomputable def shape : Shape := (BankGlue.unpackShape 883 0x1637204588538298382984588588045138487983881387983885312848828812488409860989284868831689816285889658884508808850381883883806888402588574888788285880253848291883868854738188188317288878817286886887288876384818851888486188825388854088038788870688887402951479879298487981794887982950488804888029512940979809639994297909829368996154798290984829854829848851948819829501482968848298188061588858868840529748188829788295880529471296882981688871296038985098829638958816290885298862985882976418815298885481888486188829547088807168881887887608884887350924884088603888809284885094290689829601988909429829689435028788288028885029748882980298835026388967381984838892860788880286588928850296741981958848518889296708887980296578889298634709285880928872095880958809258851898470929588092958872909518918909295148891893754092882098098409828098450980985092880987540929829091894098290984509809850929189098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3037952.mids PN4.CrossLeaf.Archive.CrossStrict3037952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3037952.numeric) 158 98) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038208.mids PN4.CrossLeaf.Archive.CrossStrict3038208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038208.numeric) 0 216))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1299 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6659
namespace PN4.BankArchive.Chunk6660
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7305001; DFS class starts [3038424, 578963, 35162]; lengths [477, 84, 5]. -/
def input : Box := [(0,2048),(0,1280),(10240,12288),(7680,8960),(-2048,0),(0,2048),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500815136626263406247921372127655165730515374077553663819776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1131 0x257043281882916898328791882979168984382983829798043281688829164884886883218816886882916578808858867888432880291888328088290618888074386298863829798588436886291888638295188838874388688463888638885074312689679098928679881267909896790948892679886790987958837912689609892868879162098095989625985909828598431264884886478805885884788508882688648098485881624788058858847088088057838878857887882478850888547880798788478807988642878820980958824858854788098487883162578088088570880488488078488788250888507948878808862578885780980982588509886125708804884880784887885074382818838aa7438838288438088a07438838688438688a748843886882578098780985709189094880978488125079878808850794638896a9768848807964889788527880978488280987430128888012868828688188307961888798790612888188688403162882886881648285882848846886288831881688488306128588288128886188806125885784887882857888152878885288861288858807463128588815287988528885381983886317958858879512809828818853198791981984631528488852888152488478807888788548288853188128788788188635128088288188512088074884887882809812888531881288838874638018883886308805798885388846301888051888850388886305888051888853888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038208.mids PN4.CrossLeaf.Archive.CrossStrict3038208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038208.numeric) 216 40) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038464.mids PN4.CrossLeaf.Archive.CrossStrict3038464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038464.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038720.mids PN4.CrossLeaf.Archive.CrossStrict3038720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038720.numeric) 0 181)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1427 84)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 346 5)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6660
namespace PN4.BankArchive.Chunk6661
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7306132; DFS class starts [3038901, 579047, 35167]; lengths [288, 240, 19]. -/
def input : Box := [(0,2048),(0,1280),(10240,12288),(8960,10240),(-2048,0),(0,2048),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500815136626263406247928018369046138328138245232591321972736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1093 0x295074129679309495989929679309488979539997916293095948999629359409999592934899416472903588935889290358893892903572813898478828a728688485286888935784808878894729509389098529038982908852903796482889937889297309890389389472963098953893896293098952938929862930978588952930978892937889612953074213898aaa74280389879a40a28aa930746285a8528886a5a846aaa7460888678088846058885886a89293570914889094109891a97091488909418918991529307946a9a746889460288886a9929307964889768864888952937091489909488929309788974016297938929358892967938939916298868879061293598929389159298598613898598401467298298729886293788952938929788476886886293895293893894168878861298815888061293570884808878488929357848878895129378488929378891329893896132958893298951389389188074615297930989293895297938929389519293891986795129309892934889129389298579192987919846514729088290882973088903893894729882973893891729488483897488488517294838948298738948817888651293074868846886887488488929309788913290889329895132908893298913898746051298818858850188886750199985012988801888579018888460514829848389178885188850178888088650132989389188018885018888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038720.mids PN4.CrossLeaf.Archive.CrossStrict3038720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038720.numeric) 181 75) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038976.mids PN4.CrossLeaf.Archive.CrossStrict3038976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038976.numeric) 0 213))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1511 240)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 351 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6661
namespace PN4.BankArchive.Chunk6662
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7307225; DFS class starts [3039189, 579287, 35186]; lengths [39, 45, 0]. -/
def input : Box := [(0,2048),(1280,2560),(10240,12288),(7680,10240),(-2048,0),(0,2048),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500815136626263406247928018267634090309880253406322813321216
private noncomputable def shape : Shape := (BankGlue.unpackShape 167 0x32750948809488509418913889094885709413889138798909413809891309809890974189168894168891688972950941098917909890941688916798895290941094889109638989290941609889165098889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038976.mids PN4.CrossLeaf.Archive.CrossStrict3038976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038976.numeric) 213 39)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1751 45)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6662
namespace PN4.BankArchive.Chunk6663
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7307392; DFS class starts [3039228, 579332, 35186]; lengths [128, 91, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(7680,10240),(-2048,0),(0,2048),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771281870668312571301507539671094986016791296639285793306722304
private noncomputable def shape : Shape := (BankGlue.unpackShape 437 0x15320794638291889638295989748946886890794631528488858815248879498287985284888963591885912888974638088894603851888388058886308805988929079465147929098297909847299829379991794829873894889659132909893298997460519985885989460514829848818851888509896059188598932079488748848807946518889653888974884688688029796451798885188892974688658884658886588853270948909488097418994168896189972909416899929094160988961598993270980980978488729094880929488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3038976.mids PN4.CrossLeaf.Archive.CrossStrict3038976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3038976.numeric) 252 4) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039232.mids PN4.CrossLeaf.Archive.CrossStrict3039232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039232.numeric) 0 124))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1796 91)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6663
namespace PN4.BankArchive.Chunk6664
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7307829; DFS class starts [3039356, 579423, 35186]; lengths [235, 35, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(7680,10240),(-4096,0),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614741276429066706563027006915337665157158118901760
private noncomputable def shape : Shape := (BankGlue.unpackShape 539 0x42361029488804888017887887889016374288285884288285887429829588429829588735482882884588529883485884852988364788728828874858848588647887298295887485884858816348788487887384883848836487887886487887882362901578887858815888029158858852988960135274884887480388840388803868882784887488488529740188807968884048688806188588829748068884068880688835278488748848827887848857294884298291887294884298298315278878828854878878815729848878298548788788031527848874894882878852788784887828815297489408868929784885729842982987298298315288857888157848878857888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039232.mids PN4.CrossLeaf.Archive.CrossStrict3039232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039232.numeric) 124 132) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039488.mids PN4.CrossLeaf.Archive.CrossStrict3039488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039488.numeric) 0 103))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1887 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6664
namespace PN4.BankArchive.Chunk6665
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7308368; DFS class starts [3039591, 579458, 35186]; lengths [320, 59, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(7680,10240),(-4096,0),(2048,4096),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849978376037127463456625751463648783893788488020147467993088
private noncomputable def shape : Shape := (BankGlue.unpackShape 757 0x0246132975088854888932975885889135788893578889631295708808878852978829893152908885889461753024884688658882848840296882980296518888296883028828840880885430880298830286882880296788829834808848088735409828098488540982909848854388309809834884881573092880948834808848088738838857348848834884887388861532074884887488488074653888865188884653888865388887486884688688029746518888657918888465178888865188882974688658884658886588832078880748887880729488296887298298532709809809748848872909488092948832788780987294880985130279879828788079298748829832878872980981378878838824631078887889318896310588858893518889461073528885488834884858837887883705888088705888048881730880885038888378875888631052878828858850782888088051297848872982981788815885885310880881078880883188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039488.mids PN4.CrossLeaf.Archive.CrossStrict3039488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039488.numeric) 103 153) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039744.mids PN4.CrossLeaf.Archive.CrossStrict3039744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039744.numeric) 0 167))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1922 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6665
namespace PN4.BankArchive.Chunk6666
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7309125; DFS class starts [3039911, 579517, 35186]; lengths [125, 103, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(5120,10240),(-4096,0),(0,4096),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056037263339272480384140451139606920157878249244858911532531712
private noncomputable def shape : Shape := (BankGlue.unpackShape 455 0x37254093818909318912889409381890963888540913688096889091368867987989094136886889163888954092138488913486884788609878892093168891628889091360985098860958850988940923868816388388920963888096138588913889752409132989909137968899094130968809688917963098098359859892094163893899613899138994091630980983889091679388579889540921348688991347098860980980948688920913629098588990916309588097883095880958894092163893899163788788387889092613899389613509885098891538889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3039744.mids PN4.CrossLeaf.Archive.CrossStrict3039744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3039744.numeric) 167 89) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040000.mids PN4.CrossLeaf.Archive.CrossStrict3040000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040000.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00282.records PN4.Certificate.Domain.DomainBlock00282.all_ok 1981 67) (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 0 36))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6666
namespace PN4.BankArchive.Chunk6667
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7309580; DFS class starts [3040036, 579620, 35186]; lengths [220, 185, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(5120,10240),(-4096,0),(0,4096),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209599374402645096174659674445261624010841082016617852519333888
private noncomputable def shape : Shape := (BankGlue.unpackShape 809 0x13579024316288968961285798858896312888159859894613579288798579094887909835788788572809848878896135928098592098098359288592889246380188896359859894631078880880178878818896359188590188897902461388896188946153879885388896513888188924689689461388896538889572909463091880199158859899024613295798798935297888996315929859899461579430990983909979348098480985732099098499348098480997328848838488965913092880979832878874890989246307188889963598994601735885498953888735885885388873188188381889659301888018889709429653188188188929653988902465179838918896513898894651793887881889651379879838818892463899638994657188188896538188893572909419994092638896138788992096388909613859899729094618996894092868920980968957209419994091635999999409261389996173883889920961389990961593889972094689689409618990968940926896189909268965889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040000.mids PN4.CrossLeaf.Archive.CrossStrict3040000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040000.numeric) 36 220)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 36 185)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6667
namespace PN4.BankArchive.Chunk6668
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7310395; DFS class starts [3040256, 579805, 35186]; lengths [46, 93, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-4096,0),(0,2048),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841944613931361490319321088497039690555286899329356086594519040
private noncomputable def shape : Shape := (BankGlue.unpackShape 277 0x2431679094288288967940980985790980979816097945289289529899679094588529985097948909794883179609594899796590985909879160945929388996590942999594994136790924888967920954884989936794288209887952880986279094859992579909891793609592889609259489997963259098590982590948993592885924899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040256.mids PN4.CrossLeaf.Archive.CrossStrict3040256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040256.numeric) 0 46)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 221 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6668
namespace PN4.BankArchive.Chunk6669
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7310673; DFS class starts [3040302, 579898, 35186]; lengths [322, 83, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-4096,-2048),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614695604502886823364056148404784544249732340400128
private noncomputable def shape : Shape := (BankGlue.unpackShape 809 0x21364705828828805885880752882885283882887528828852882887509488094884508808850288288028886740523818838188238188188528828805231881480984883814809882381689838168985238088380882380883818840524884882885288288052318814878848788318814878848788231881688817388878852384808838481882381881688875094288238688688094288288540288288026381889613879889268861888402888026896892883647098098709588509809875409809848098458850980986470958809588709528828850928809288754098092884098098540980928848098136470288288058858807258858852882887258885288288709548848845088088502888088647025188188925889052892895289289072538148883818895213848788483889217887889275388088514888188975092488909248895402892890261388899268894088026899289364709858870958850980987548098480984588509809864709588509809872095889509289092897540980928909488450988509289098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040256.mids PN4.CrossLeaf.Archive.CrossStrict3040256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040256.numeric) 46 210) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040512.mids PN4.CrossLeaf.Archive.CrossStrict3040512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040512.numeric) 0 112))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 314 83)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6669
namespace PN4.BankArchive.Chunk6670
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7311483; DFS class starts [3040624, 579981, 35186]; lengths [567, 112, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(5120,7680),(-2048,0),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614741277125951701534329510848719553353808087105536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1357 0x1367052438838798438838798248388483885248848824884885042381883818823816888318816886884238838823808838088024381883868843818838688248848850792438838843868968972848924884880792488488728828860572431798817960989796288837916898791609288962885984317988179609897968837916898791609598960985984231648848848688164788028588288478850880886478809847885288831648848848688164788058858847885088088467887886098588231627887858852888628588588162570880880788857088048880784887885207988079878802888652788780982098098520980982883167088508885088867858858816705382883885885043883828848804884885079488788079886570980980978850978809872431886158885198836798867951888579884368861588851988637987915888385798842361881886154878885488851888631881548788854888538188188263188512808828818853818886351888510788809818853818885724380179888379879068884308801798883790887906188884230188801648848848688168883108880164885886881882306188868806157888588158886188830618886880617858858815888618887243868863808884386886380788808842638018883886381885088826380588858863805888588507942631881548885889631881548885889263188591889631885918897246388894638889426380188886038188882638088960388890792465388896588946518889658897428828824884883657092848840928809288097288428828850972884288288097848865709241891388941891387989094213889138098921380989138098909724884818942189189218918950972489489421891892689689097288488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040512.mids PN4.CrossLeaf.Archive.CrossStrict3040512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040512.numeric) 112 144) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3040768.mids PN4.CrossLeaf.Archive.CrossStrict3040768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3040768.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041024.mids PN4.CrossLeaf.Archive.CrossStrict3041024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041024.numeric) 0 167)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 397 112)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6670
namespace PN4.BankArchive.Chunk6671
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7312840; DFS class starts [3041191, 580093, 35186]; lengths [269, 90, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(5120,7680),(-2048,0),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614741277125951701534331986766577055977315047063552
private noncomputable def shape : Shape := (BankGlue.unpackShape 717 0x163705243883879848389248388488524884882488850243818831881688688438938924838088488024381883868848824884887025431798817962899796887931689816209899628984368861588819863798791588857938889524380188879308801888924638886038888950243164884884868816428920889458852898468862895883167088588508886788588162705888504888088952079889208896275885098895278892899243018880168868818830618886880612788928918861888902461385488838588513888863518885120889289188538188892461088858860538888893507924689689488724898248848807924888728828850279463188154888588963188159859899724688992460188886038889902794658896899274884889637520948809809288540928809288092488857209418917989920941388916388899092748841891899357092880924888092885092748948890927889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041024.mids PN4.CrossLeaf.Archive.CrossStrict3041024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041024.numeric) 167 89) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041280.mids PN4.CrossLeaf.Archive.CrossStrict3041280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041280.numeric) 0 180))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 509 90)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6671
namespace PN4.BankArchive.Chunk6672
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7313557; DFS class starts [3041460, 580183, 35186]; lengths [329, 110, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(5120,7680),(-4096,0),(2048,4096),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056037263342265635737394127023808113797958182115703736867241984
private noncomputable def shape : Shape := (BankGlue.unpackShape 877 0x7421635097980985097942882880979896350979879850979488790985379879098388163509798098509279890928996357909809852098920989530982098938826137950948809879509428884098098379509887950948848851979384981979861793509288098509248890987953288209893828919579382897984216375048288488088540880288848875042882688688482880488488540880268868828848088573098094883488480887388388637548098854888754098098488548098488573488488384887388816537048848848088702488924889408802892897308802898348848088573098098348848088738838865734884098098438838098738488483885738098483887388826153072848824884887288288072468865888468865888426538888651888826588865888742882884288288307828878807488488748848853097848809728848288378098709809851307928878807962889788378098709809813788788388615307248882488872882880274688688465888688927488488930288288027889289530978288092784889309809289153079878807928978830887885309809788388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041280.mids PN4.CrossLeaf.Archive.CrossStrict3041280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041280.numeric) 180 76) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041536.mids PN4.CrossLeaf.Archive.CrossStrict3041536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041536.numeric) 0 253))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 599 110)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6672
namespace PN4.BankArchive.Chunk6673
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7314434; DFS class starts [3041789, 580293, 35186]; lengths [548, 70, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(5120,7680),(-4096,0),(0,4096),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056037263339272480384140437847326967260555234491448387153446912
private noncomputable def shape : Shape := (BankGlue.unpackShape 1235 0x57243016794887958864885881688688016794588588579488798679485885798816798868837960159859818801598880796159489598159859867918879188410367928879867925889579828936886798803679858867928952898368868807916359825989359859863598598385987961388388138838842103647887588588758848588647588588752888528828875488488485886348788478878837887848836048788488075884887880647887588588754888485886487887881603478857888472895885278897883488485880357887887548885488835887886034878847887588588348848588073588588538848873885882610375288288542882882885724884884203888038882038880688872488488428828837858857848878830572884887848857888057482884288288748848857848880135782887885728842882887828835784888572884887881358857888358858861037528828852488828875248892488952480688892488937858875885289803578288782885728924889278893578885788788103578288788572892488927889358857888053788278893828953888724613058880579888305888058881308805888385886301798798188017958879818853018880188818841603588528983880385888603858838805888610793858879388079538887981057988850798884261307588588807548885887883078880788815038788878873885886105378878878838588053878878853888150788878857888261035788857488488838588305788880578888510388803888108886105378827889388538885038289803888150388885038888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041536.mids PN4.CrossLeaf.Archive.CrossStrict3041536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041536.numeric) 253 3) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3041792.mids PN4.CrossLeaf.Archive.CrossStrict3041792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3041792.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042048.mids PN4.CrossLeaf.Archive.CrossStrict3042048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042304.mids PN4.CrossLeaf.Archive.CrossStrict3042304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042304.numeric) 0 33))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 709 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6673
namespace PN4.BankArchive.Chunk6674
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7315672; DFS class starts [3042337, 580363, 35186]; lengths [35, 116, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(7680,10240),(-4096,0),(0,2048),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841944613931361490319321101789522472500482145071666161910824960
private noncomputable def shape : Shape := (BankGlue.unpackShape 301 0x2416309795420989299420980982098098097954209892909198499963097945189189529828879095418928189429829853097941298929879094929830979489790997916309459290999409599996359409291899409592916999959430990929894162097935499419809899962309795488488992530979488930979899179620934590989999679325909489997959324098999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042304.mids PN4.CrossLeaf.Archive.CrossStrict3042304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042304.numeric) 33 35)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 779 116)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6674
namespace PN4.BankArchive.Chunk6675
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7315975; DFS class starts [3042372, 580479, 35186]; lengths [764, 241, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(7680,10240),(-4096,-2048),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614695604502900115846835617719951715799257858457600
private noncomputable def shape : Shape := (BankGlue.unpackShape 2009 0x16734052147983798798483879814798387984838798217948689798179488487985201888108882018881088805213409809689409798096288934098685884790986098509809813409860989479098609288934798685884796886098509882163548885479909848896358854888538881635488854798098488963588548885388852013488486883848813888013848688384881882016388868868801638886881884052479817909879847981790987982794816898179486897985204818884801888270199887188488052147909638890963279879879588947960985986093288850938909388147960938996093259899947960985886093289950938909826154790980979847987985479809388487985194879819861547909809798479879098547980984879851948389198520147986388588478868814888014798638958846886881488820615488858851888618886015488858818850188884305274818887481888274888748885248848828805274818887481888274888748188852788788288350247138088388138881736088588605888509883688608858837688688760985886884713868838813888173608858860588850988368865885887368860985883868824701888801738838838788178884718881073883888078880276148538884838851488884688615888588716485388854888648588841886158885882648018887188861788488788502471608850988688168887160532888388358858850938809860938850980981605388858850388886588588471608850988685881688871603588935889509389098650980985098098165038980885038980886588509882470188880716886881688871888470188880716858868816888718880276418815038888588514888846886518885887641881503898858851488884688615888588276480188858848688764818858848688753094206198986188826019880986019880980942607988960798879926019588188960195888098309428826886880942882658886588854302768987689828802748689874868982788788302671948388481588896719485884815888926071888878867018884887880267194850988485188896719485098848150988892670485988488798670188848878843028880288830265788896578889268868806257888578889268868867340952881890952109891098912889409512889288095120980989216889189435098098509288098350921488914889092189189509214809891480989092178891788975340912889092189189409288092168991893409809288409809288543098092883092189189092168891688943098098309809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042304.mids PN4.CrossLeaf.Archive.CrossStrict3042304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042304.numeric) 68 188) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042560.mids PN4.CrossLeaf.Archive.CrossStrict3042560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042560.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3042816.mids PN4.CrossLeaf.Archive.CrossStrict3042816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3042816.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043072.mids PN4.CrossLeaf.Archive.CrossStrict3043072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043072.numeric) 0 64))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 895 241)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6675
namespace PN4.BankArchive.Chunk6676
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7317984; DFS class starts [3043136, 580720, 35186]; lengths [115, 93, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(7680,10240),(-4096,-2048),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614695604502900115846838093637809218422764818415616
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x1672403514838948814868948893518818890351324868999348289916538928996548885889350138938918810688868899435207488889027889289925034173898788173268899638958873896889347188810788807888903716485888688486188893617888788997520934688601988899209348899543027689892899203617948874888993671888899430289893026588992899674235098098992350918909899435209892899523091899923098997524309893098992340980989945320989932899523098993209899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043072.mids PN4.CrossLeaf.Archive.CrossStrict3043072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043072.numeric) 64 115)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1136 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6676
namespace PN4.BankArchive.Chunk6677
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7318406; DFS class starts [3043251, 580813, 35186]; lengths [51, 87, 0]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(7680,8960),(-2048,0),(0,1024),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087454490432670768373838246696984019289014205295654910344314880
private noncomputable def shape : Shape := (BankGlue.unpackShape 275 0x42316790928488967940980987950980981679094285882588598967909428859857909488790981379609485889679094529828852099828893679409809879509909867909458859879509488098279316092598598962098095995909816095942879999609594298959499791360959489960959427988996309594890959428893590985909489)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043072.mids PN4.CrossLeaf.Archive.CrossStrict3043072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043072.numeric) 179 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1229 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6677
namespace PN4.BankArchive.Chunk6678
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7318682; DFS class starts [3043302, 580900, 35186]; lengths [377, 58, 21]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(7680,8960),(-2048,-1024),(0,1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407074573797371016429145860146202085573147903101733217255424
private noncomputable def shape : Shape := (BankGlue.unpackShape 911 0x2136470285882880588588052788783848872882838852788788782885470980880792838878288470988709808864705284838828483885288288052848828852888057238148288831488814098a48a24387883188a4387a8a723861888318861588858824388385a84738885a68857238838018882483808840880a87280388824884805888547092880288288079263848a96478838a9728608882688648088874098092884088028689288364709809809578878847588588509788788647095880958809572882887288288547098098097288288470988709809813647058858805885880572882384883887288238885728828878288547098088079238887828847098807987886470524838882488852882885024888288028880572314888148a48a3188148a48824738a188a417888a72318851689868863818858824758885a688478851a8688572038188803888240880a8480188872038880882485088848588547092880288288079264788a96481a89726888264808886488847098088709288062889628883467098588758858865097887098098570980987886470958850980985097128891288970928809128894750980985098850972882887098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043072.mids PN4.CrossLeaf.Archive.CrossStrict3043072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043072.numeric) 230 26) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043328.mids PN4.CrossLeaf.Archive.CrossStrict3043328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043328.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043584.mids PN4.CrossLeaf.Archive.CrossStrict3043584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043584.numeric) 0 95)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1316 58)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 370 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6678
namespace PN4.BankArchive.Chunk6679
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7319593; DFS class starts [3043679, 580958, 35207]; lengths [342, 111, 116]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(7680,8960),(-1024,0),(0,1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407074573797393852740678299231340004735154693034045989732352
private noncomputable def shape : Shape := (BankGlue.unpackShape 1137 0x2316507238487983488417988a2438aa4aa723848838487982438838a4380a8a0273848843868838a734884688679884386a8a2738848873848843868838688502794388388794386a96a927848874894688689027968979648892788788657209809189092488481890927887848850927887848809288615072431a288aaaa724308801a88379aa4301888aa2aa027436188865a85a86a5a8a74361a8588aaa724386886380a858840638a58868860a3885a82436886a8a46a5a8a5097214838891438879a942138891a921a9a0972148891486889421891688921891a915079246a9aa7264388948946038a88924638a86a946a05888a02796458889796a92768864888764888648885097216889164898924189841688961899092788786881630572348841a8a34884188a42a38aa72348846886a843883868842386a8386a82a38a5723848798483879842380a8380882a38a724838848842386883882386886885072aaa7240a38aa403188a38188aa0724635a8a5a8a463188a538a8aa7240638a868860a7885a84063888860a850888426a5a860a85a8a3507942386a96388926a96a972489489426888268980796428828897628886488850792aa7246038a889460388889246a588a460a88a079642a5a8a976248848828862488488288635709218918909412889218980972884189288509721409879a914879a9412a09892a1a90972148688914889421688918921a918935097288418928809788509721489914899421688918921689918909728864888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043584.mids PN4.CrossLeaf.Archive.CrossStrict3043584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043584.numeric) 95 161) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043840.mids PN4.CrossLeaf.Archive.CrossStrict3043840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043840.numeric) 0 181))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1374 111)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 391 116)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6679
namespace PN4.BankArchive.Chunk6680
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7320730; DFS class starts [3044021, 581069, 35323]; lengths [332, 28, 3]. -/
def input : Box := [(1024,2048),(0,1280),(12288,14336),(7680,8960),(-2048,0),(0,1024),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500717056911647989360986437917920021860621277397240873239552
private noncomputable def shape : Shape := (BankGlue.unpackShape 725 0x74203167987986881679485885798867948858831881688688013679879867948588795883688679488788138688386882790361598815988615948959815985983688618818879061359859489385981359859838598613888188420136478852888478858864788578288788478857887883648588485886478857887884788578881364888648588488368864888016347885884788578288788354888547887884886348588478857887883488548848816384883858863848838820631572882848827887885784882881572048880487988248038884038880a8728048882488488572884288288728848831528788852888157280882488488288578488288631588588157848878857888318815885880613572884828878488572048798804888420388808820a80a872048880884288288357848878857288428828872884881357848885720888428828878688537887288488388613588578878835885788813858853888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3043840.mids PN4.CrossLeaf.Archive.CrossStrict3043840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3043840.numeric) 181 75) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044096.mids PN4.CrossLeaf.Archive.CrossStrict3044096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044096.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044352.mids PN4.CrossLeaf.Archive.CrossStrict3044352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044352.numeric) 0 1)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1485 28)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 507 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6680
namespace PN4.BankArchive.Chunk6681
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7321455; DFS class starts [3044353, 581097, 35326]; lengths [421, 78, 3]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,8960),(-2048,0),(1024,2048),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500815138122841082874765960368230910349846688828735547785216
private noncomputable def shape : Shape := (BankGlue.unpackShape 1003 0x074261350979809850979288098357988509798098519387981986153790980979488309809853798097983809851938098198265793109809810942888094897913809838857919384887919867951309809428883098094881380983809857919384987919842615347887088088470288808870285882880285882883788748088488534878847887098098378878851370988709848088378874888138788388615347887088088470288808870258882880258882887384884838853487884788709809873884885173098480984838088738488483881788788265130278488768848827887880276488846588868876548388854888456388886a827688488764888468868830928809278878488130288802868828830980985130288806288968830980981388865130724888428828872884880726458853888548886485885884256a885688826a8658887264888648884258882883097880972884881308806785888688309809851308806579889688309809813888742603188158883885038888601538885881880518888260579381887938857888507938888607198513888188785885079188884260153848838853848881588850138888088610538488388588053848888501388881882605318812878828838188538885038188886051387848838788188518885018888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044352.mids PN4.CrossLeaf.Archive.CrossStrict3044352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044352.numeric) 1 255) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044608.mids PN4.CrossLeaf.Archive.CrossStrict3044608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044608.numeric) 0 166))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1513 78)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 510 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6681
namespace PN4.BankArchive.Chunk6682
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7322461; DFS class starts [3044774, 581175, 35329]; lengths [21, 89, 0]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(8960,10240),(-2048,0),(0,1024),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087454490432670768373838253343225410261611828166809948002467840
private noncomputable def shape : Shape := (BankGlue.unpackShape 219 0x421679093452982895929098452892995929996790934588529929945895189199795093489909348981679093459299520989209899967909345885289289957909324889979093299927916094593999964095939995943099997916094359299999609359428999594309899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044608.mids PN4.CrossLeaf.Archive.CrossStrict3044608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044608.numeric) 166 21)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1591 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6682
namespace PN4.BankArchive.Chunk6683
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7322680; DFS class starts [3044795, 581264, 35329]; lengths [530, 284, 162]. -/
def input : Box := [(0,1024),(0,1280),(12288,14336),(8960,10240),(-2048,0),(0,1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548407074573797393852392235801745689990746281966178952999354368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1951 0x421647053248138884813879838824818848179883248588485188824858848518883528488284885284882848805324878848788482788788328488284885328828832882880753214328828098a4388328aa14309809aa43098098a21429098a42909829a1a43098688a3261548a48854888519886154388a48388548a488519488198261548a4884858851988651a48a148a8519488198532aa2aa324758885a6a84751888588a2475888a475a88a7532041881388880148a483881882048129888041881aa4818832064888806158885886882064888806548885886885324078880a78840718888a24088a40a8a324805a8847885a68824805a8847885a6885470932868928488032488487882488487883288288079326475888a96a9264788a96a9732601988860198882604888960989326480788886480a859826480a88648a48874093288288093288628884032886893880362588548889625885488893286886288864709358858850938809388093752818928852189148098928189571288921891488971288928189547093880938870932881288909328189281894709388098709388309809816470532481798899324815888995324889932488995032487889932899032488993289950723143098aa43098688a9932a997320148a486881889932470a88a9970325164388a9648a4886148a81989932061588858868899032475a88a993247885a68899547093268899032487889932899079326a99973260198889932648a5889974093289909328994032899389032654888999328996475093890938950938909389509732189993214889997093289909321899954709389093897093289909321899947093890987093890938926150a73240a1a388aa240a1a798aaa037246a5a198aaa7246aaaaa3724605a858850188886a5a8460a5a850a88a2aa724605a8850a886aa460a5a85a8aa57093214098a914098a9124098a4098a9093421a9aa41a9a0937214688679889146886a894216098891a921a9a71246886798846886a894126a8a91a9150793aa3724605a880989460a5880989246a0a8aa72460598899460a1895989426a50989aa03796a9679a93762488485882886245888a28876428828588488642588aa548885097321648989146899912489468999342160988916a89261a991a94126886a8916a990937628886428828887614889864189881650a732a99a0372a9a9732460a5a85a8a993a95079a732460a188999932a9903796a993726485a88962a92899650973214098a999342a9a909732146886a89993241a9a9950973214689999932416a891a99930972688926488899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044608.mids PN4.CrossLeaf.Archive.CrossStrict3044608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044608.numeric) 187 69) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3044864.mids PN4.CrossLeaf.Archive.CrossStrict3044864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3044864.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045120.mids PN4.CrossLeaf.Archive.CrossStrict3045120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045120.numeric) 0 205)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1680 284)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 513 162)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6683
namespace PN4.BankArchive.Chunk6684
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7324631; DFS class starts [3045325, 581548, 35491]; lengths [377, 122, 16]. -/
def input : Box := [(1024,2048),(0,1280),(12288,14336),(8960,10240),(-2048,0),(0,1024),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500717056911647989360993084159310994458244148552278531392512
private noncomputable def shape : Shape := (BankGlue.unpackShape 1029 0x7240167934858848588579348848979388679438838879538981679488798688790613594895949959348948915943989594896138881598840167934858897953289938967389348897589538981786886788879016359489959439996359489959489163895986389598420164735885885388873528828852888532882883288288475388858857328883288288738838847638858863885886375885887588588537887887881647883588788478857888468863885880164753893895389853728928997328993289954738938973893289947887389389647588588537889738938954788738938947887881647885389854884886485885488820615372048798804188a842048a80a82aa720487988048a8420a80a82aa372048880486888420880688820880a8720488804868884280688820880a8573218818812888342882818842881288837288428828871288842881881537206888048982488406888689720489804898428088286893728862888762888648885372884288288712888428883786887886153784887848837887885378878838815378878838853888016573204188a8993420a892a99732048688899324068880a89957320489899324068886899937289628989657321889934289218899732899324889957328993248899378896175389389530488893895783897838915738938938957888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045120.mids PN4.CrossLeaf.Archive.CrossStrict3045120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045120.numeric) 205 51) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045376.mids PN4.CrossLeaf.Archive.CrossStrict3045376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045376.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045632.mids PN4.CrossLeaf.Archive.CrossStrict3045632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045632.numeric) 0 70)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00283.records PN4.Certificate.Domain.DomainBlock00283.all_ok 1964 84) (Key.domain PN4.Certificate.Domain.DomainBlock00284.records PN4.Certificate.Domain.DomainBlock00284.all_ok 0 38))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 675 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6684
namespace PN4.BankArchive.Chunk6685
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7325660; DFS class starts [3045702, 581670, 35507]; lengths [478, 159, 20]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(8960,10240),(-2048,0),(1024,2048),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500815138122841082874772606609621882947469559983773205938176
private noncomputable def shape : Shape := (BankGlue.unpackShape 1313 0x074261579093482884990979388579093488879388519793881986157909348299909793895790938937989519793891982679514093289288093289288409398093881409809843883885791943888791986795109439932899309488914309993098934889579194389389197984265147032882883880388388703256888561888825688856188883288288032568885688825885688832882884730980983887309809830980981740880388848038887483884838851740980938840880388874838848388178878865147032899389038938970325618888993289903256888993289947098098709389093891740880389848038987483894838951740980938940880389874838948389174888788265103726451888579a848864518885a8548882465a88a45a688a7624518885a84518885a852488488488452aa628886a5a83726488864858858824688688465088886a87624884858848588425688865a88628a80937268818942882887162888946189868810365288886578488883657888865888309809851063579288857948889365788886578888630980983881608888651037264518885a8548889245a688a993726485088858892456a886a899093271894889910365289889362898930989510365792898996357888938930989163898874260157938885798818850188886015793898578881885018888267059890513488488488188518885790188878867019588198051438938938918818857901888788426051478873883884878817887885148881885017887881880188865014788738938948788148880178878818850178878818801888265013728828872884883784887881388801388885013888808865013728928993289913898013898850168888088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045632.mids PN4.CrossLeaf.Archive.CrossStrict3045632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045632.numeric) 70 186) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3045888.mids PN4.CrossLeaf.Archive.CrossStrict3045888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3045888.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3046144.mids PN4.CrossLeaf.Archive.CrossStrict3046144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3046144.numeric) 0 36)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00284.records PN4.Certificate.Domain.DomainBlock00284.all_ok 38 159)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block34 PN4.Local.CapBoxData.ok34 691 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6685
namespace PN4.BankArchive.Chunk6686
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7326973; DFS class starts [3046180, 581829, 35527]; lengths [238, 128, 0]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(7680,10240),(-2048,0),(0,2048),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771281870668312571301507539671094988492709153781621330077040640
private noncomputable def shape : Shape := (BankGlue.unpackShape 731 0x53079426153794809879409909837987948853487887480984809837887889615379480987940980983798794885348788748098480987388488926591309809838609899659130980983809897426031981983880986019588188098942601538788388538883858850198886015387883885388815888501988826059388598960591885989079426517940938809369968974098093884098093881794809874868848688965179409389093628999740983994098093891794098098748399483899625916093798896309809895916093798993609899974260199188598601958918899426051749848974884881788851488818850198886051748848878817888158858850199882659013888896059168985989307946251388885179888962513888851388889742688688625885888462508885882886258858880796425179878885179878882516098988516389988974628588862588579882886425088850888258858842888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3046144.mids PN4.CrossLeaf.Archive.CrossStrict3046144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3046144.numeric) 36 220) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3046400.mids PN4.CrossLeaf.Archive.CrossStrict3046400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3046400.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00284.records PN4.Certificate.Domain.DomainBlock00284.all_ok 197 128)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6686
namespace PN4.BankArchive.Chunk6687
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7327704; DFS class starts [3046418, 581957, 35527]; lengths [104, 100, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(7680,10240),(-2048,0),(0,2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849782213614741277125964994017111456043965295669380961550336
private noncomputable def shape : Shape := (BankGlue.unpackShape 407 0x63509742109891098921790989179098942109388910968892109638889109638889097241688916098894168891609889421609889165888921650988891658889570921409879098914098790968890942109486889109688921096588891096588897092416889167988941688916788890942160988916509888921650988891650988895309742168991688994216098891609889261098991609899709241689994168999094216098891609889216598991659899309742882884628886288809742882884288288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3046400.mids PN4.CrossLeaf.Archive.CrossStrict3046400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3046400.numeric) 18 104)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00284.records PN4.Certificate.Domain.DomainBlock00284.all_ok 325 100)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6687
