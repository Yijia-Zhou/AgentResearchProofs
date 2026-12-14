import CrossFrames5103616
import CrossFrames5105664
import CrossFrames5107712
import CrossFrames5109760
import CrossFrames5111808
import CrossFrames5113856
import DomainBlock00519
import DomainBlock00520
import DomainBlock00521
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData062
namespace PN4.BankArchive.Chunk11488
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12466452; DFS class starts [5105158, 1064670, 63511]; lengths [480, 384, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(8192,12288),(12288,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711032290529198016171878646800751801384442854549672181760
private noncomputable def shape : Shape := (BankGlue.unpackShape 1727 0x31760524317605428823188882488854828828805482882885288860548288288528880929867095482884880954888709548880958817605482982985298805488858806548889658886709588098709809831765024315788958915898943589892430888948995024638899489248948996052473889948995248948995092989675092438894899509248989750924898950929891076529489952948995629489997652989529896529895298909675389958975898437621058880981088098210880981886210880981882109809818876012889218880218982880621898219982688837605214899148999251489489915898250148991889108809826051489995188905199951889106896886098098076215489991589952189896251899189219919976218818821888265891881889524301762588828862888675888788761881881688801768886881788688301765238889528896528895298967528895897589589761288589158981688688017658986886788788178868843076188288268887188188076882887883072618818818688261881881887268818821888076288826888788905246317095889709891097890989361750929899509789996109758990958994637218882198870199828896372109809818820589819807199298718889952436107898088961088893601758995891789890168986894360288896088936072888288906898960524371609298960989971096890989371095629899509689997109568990958994732618819818820688818897320658919916898109868802688199268889925437012988188970188893701529895891889701888995473028880889370218888970889909294537897899537689908896709542316709880989109893109688909688231096788891098930967189818909688909542317098991893718997892371098991893709897098997095423168991893618996892316098991893610989968990954293699829367899891076529430761891896189876882989307612989189618919967887889952943601998993061999689996529473088993706888999976429530788899529306888994529389952938996452938995293899429538995298967094529309899529309899094529389952938990974529895298945298952989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105152.mids PN4.CrossLeaf.Archive.CrossStrict5105152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105152.numeric) 6 250) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105408.mids PN4.CrossLeaf.Archive.CrossStrict5105408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105408.numeric) 0 230))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00519.records PN4.Certificate.Domain.DomainBlock00519.all_ok 1758 290) (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 0 94))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11488
namespace PN4.BankArchive.Chunk11489
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12468194; DFS class starts [5105638, 1065054, 63511]; lengths [261, 217, 134]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(8192,10240),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009360541444328499204304796997580372414219841316149533691887616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1223 0x5436170a2a543a8aa0542a7a92a7a9a254378983a0884aa54837888430a883a8709543218909828832a09821898432a0982a0983a2a09809543288832888432189788288321a970988288107524aa46a96a9a97254368983a84aa5483884368883a852948829483887095432888328884326898288326a96098828809548388432988329880167542930a893a93a954298329893294789a9754298293892934689a999167329584889329588973295889358298967354884809893584889735848893588936710a2a54aaa095342a09821a909842189828834a2a09842a0982a098102a54a7a9a254a3a8a54378883884a3a8095342882884884321a970988288321897882881072a54a6a9a97254a3a8a546886884a6a8295488438887095324884884883426a96882689842882880953488843298832988016752934aa9a29354884aa972953488934aa999167329580a89329488973295889329896735488409889358488973588938943670a1a342a5aaa421a9098092a801a9123a4aa437a08807a883a0a834217a99750988821a97098588421098909821a9098107a9724aa435aa058883a0a829340588876a980488870934216a99650988821a96098588421689909821a9098093294588678992948801673a929347a9a9729345aaa99916732904aa8932904888973290488893298967309488930989730989309893760a1a43a092a589901a912a43a0a894321a9609809821a90989601a912a43a0a894327a957a8921a9098910929435688908890943297689829890176a2943a9964293a99991763294a993294899632948992938976340989934098996340989934899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105408.mids PN4.CrossLeaf.Archive.CrossStrict5105408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105408.numeric) 230 26) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105664.mids PN4.CrossLeaf.Archive.CrossStrict5105664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105664.numeric) 0 235))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 94 217)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 23 134)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11489
namespace PN4.BankArchive.Chunk11490
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12469417; DFS class starts [5105899, 1065271, 63645]; lengths [403, 163, 35]. -/
def input : Box := [(0,1024),(0,1280),(1024,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009360541444328499204304796997580373652178770067461287171866624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1201 0x54302675412358888912a3889142a31888a9514872889914723888972a89975148689914623888962a89951991996715488482889158488971584889199267154808840388803a885483884388309881548848854884887518814884885188188671588588188718818806271548388430888302888891548848897158891892715848891997189199267135888388188718886788788326075142a38823a88914aa915427898288427a978972a89971540888402a880288854388843098838814588588458858807514689891462a8962a89919971548848858488148858806715488428889158488971584889199671588588188718818806271534888340a8088488914588388971588918927158488919971891992671388388188718886788788432067142a53a0883a088a914725aa588972a58899714625aa588962a588991996714023a83883288802a38832888340980980981402888023888834809809871402388880238888345886880981048883488807612458851881884889124888961248789891996712048888348881881788788026713405288858802a8288480889134789708894889713458860889488919967132488889189718919926731088883188873188886718887883206714a994157a999971462a58999941999671402a3589832a8894309589098914058989435898971402368888894360988891408894890671425188989914258989971426898991996714894388918489718489188027614305a9589088991436589989961435898991996714388991489971489919926731489489831888731888188671888788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105664.mids PN4.CrossLeaf.Archive.CrossStrict5105664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105664.numeric) 235 21) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5105920.mids PN4.CrossLeaf.Archive.CrossStrict5105920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5105920.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106176.mids PN4.CrossLeaf.Archive.CrossStrict5106176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106176.numeric) 0 126)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 311 163)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 157 35)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11490
namespace PN4.BankArchive.Chunk11491
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12470618; DFS class starts [5106302, 1065434, 63680]; lengths [380, 38, 15]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009360541444328499204304796997580373652159880601529808658121728
private noncomputable def shape : Shape := (BankGlue.unpackShape 865 0x23540671254838834aa48854883488835482884288288580488812548834888583885348883488817254883488858829875388328885838867123888328881288871288818806712354884aa580a835804888088352488824884885808812354884880883488835288288588712358488588588358288588129835888671238883881288871288818840671230a48a04888304588a808832041881a8488048588802888123047897898088304888832048880880887123045886894880488830488883204888048880881293883298867123888388128887128881880761234a90a8340a890489834201a88058989402888912340a890489834898342889489612340a89489438893428894891294893489876123088883288812888612888188540167329898788678878861888016732989878867888688401673298987886788816888017632989389638986788788768883540267158858818871888618818826788880267105888388188718886718887882688840267103888388188718886718881882678888026710489834898188718818867188878826788868854026888802688884026888802678886888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106176.mids PN4.CrossLeaf.Archive.CrossStrict5106176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106176.numeric) 126 130) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106432.mids PN4.CrossLeaf.Archive.CrossStrict5106432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106432.numeric) 0 250))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 474 38)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 192 15)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11491
namespace PN4.BankArchive.Chunk11492
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12471483; DFS class starts [5106682, 1065472, 63695]; lengths [24, 29, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009360541444328499204304796997580373652159880961823276405899264
private noncomputable def shape : Shape := (BankGlue.unpackShape 105 0x093254109688910968894109688910968895409168890916889409168890916889254109891098941098910989540980984098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106432.mids PN4.CrossLeaf.Archive.CrossStrict5106432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106432.numeric) 250 6) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106688.mids PN4.CrossLeaf.Archive.CrossStrict5106688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106688.numeric) 0 18))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 512 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11492
namespace PN4.BankArchive.Chunk11493
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12471588; DFS class starts [5106706, 1065501, 63695]; lengths [133, 140, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470313125585455124682858779456100653381294334761186783844646912
private noncomputable def shape : Shape := (BankGlue.unpackShape 545 0x10245731609295989609548874999910963298990968897310962979996097398990199163899688957316092948896097584989910963298990968897316092947899960947398999019916329899688945732065199199199618880619986880261991996882688897320619919961888061998188026199868828895732601991880199806199868806219982882688897320619919961884890619986880261991996882688892345706129889689970612988968995706129889689970612984899689945071889807188985071889807188984530728888830728898088530728888088370268888808809325417098991709899417098997109899450987098857098870988245885884588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106688.mids PN4.CrossLeaf.Archive.CrossStrict5106688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106688.numeric) 18 133)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 541 140)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11493
namespace PN4.BankArchive.Chunk11494
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12472133; DFS class starts [5106839, 1065641, 63695]; lengths [154, 126, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693187823600255686715087148391341626311487713329445077361115136
private noncomputable def shape : Shape := (BankGlue.unpackShape 559 0x1702546310972958897095864889901991729897889631097295889709586488990199172989788946310972964899970964399399990199172989788963710929499096439899901991729897889546302719919971998275888802719988288963207199199718880719987880271998828894632071991997188807199878802719987882889632071994897188807199878802719987882788892534601729897891889601729897891889460188896018889346017298978918896071298897899406188980618898543602888883602888884360288888360278888808809294538830888538836888709235461899618994168991609899548848853460988609884883460988609884880929543883884388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106688.mids PN4.CrossLeaf.Archive.CrossStrict5106688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106688.numeric) 151 105) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106944.mids PN4.CrossLeaf.Archive.CrossStrict5106944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106944.numeric) 0 49))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 681 126)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11494
namespace PN4.BankArchive.Chunk11495
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12472692; DFS class starts [5106993, 1065767, 63695]; lengths [59, 48, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(12288,14336),(8192,10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755735145557856690705580360505140247420147354354698155999232
private noncomputable def shape : Shape := (BankGlue.unpackShape 213 0x016729354062978829862988062978829829840296788829806729829829829892934507688987029889570688897068889972935460298896029889460298896029889999167293054884884889293488972935889293488967329548848893458829897329588935889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106944.mids PN4.CrossLeaf.Archive.CrossStrict5106944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106944.numeric) 49 59)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 807 48)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11495
namespace PN4.BankArchive.Chunk11496
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12472905; DFS class starts [5107052, 1065815, 63695]; lengths [334, 250, 24]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(10240,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931307980242877733139405304349976380339825097951248662528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1215 0x3761052437160a5a2a34a90489805a2a64a9952a36a48906888236a908836888609532a4098921a9098321a9489218980953241899489218983218982881065a2a74a999625a37a9789537a80788873888295374898838809653217a997489821898327898288532978829832988017653a92934a9953294689992936899652937489992938999176352908829893529829896352982989329897635098893588963588938994327065142a31888991423888995142638898991648999615024898388028885348983885102888388188065174288999172889951991996510788838818851888076152489889158896158891997615885881881688688027615340889838891538889615388891997615889189618982763188818861888768868899254307612530a88308885304898885320188888328881253088885885328888162530888858829865328888588761288818861881880176329898688678881889954302761881886188876881882788802688889909534210968890916889942109890989910254631709295899097568989019917389978899954632075199858871888071998788027199878828899925436017298978918890618898995436028888899095432168996098828899106254730199162958896578989019916896889995473206519985886880688802688828899996254370162989689188907188989954370288880889929543788899609542317899837098889909542938899017652943029678882989995294360298899996529437088999999176295348999295389962954899294896735429899953489997354899953899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5106944.mids PN4.CrossLeaf.Archive.CrossStrict5106944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5106944.numeric) 108 148) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107200.mids PN4.CrossLeaf.Archive.CrossStrict5107200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107200.numeric) 0 186))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 855 250)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block62 PN4.Local.CapBoxData.ok62 207 24)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11496
namespace PN4.BankArchive.Chunk11497
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12474120; DFS class starts [5107386, 1066065, 63719]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987133197102515106993479277301405780707226945601536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1105 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11497
namespace PN4.BankArchive.Chunk11498
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12474121; DFS class starts [5107386, 1066066, 63719]; lengths [359, 140, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987133196405616819539399780046272087310472608497664
private noncomputable def shape : Shape := (BankGlue.unpackShape 997 0x4530672154230167888916886788806189189688310880980189823016788891688678880618918968801388931888423016788891688678880168891883108809801898230167887899168867888061891891883108809801898914521809882183888521809882183888921457230888088972318881889572301998808897230199808838899145885889271456230888896230888388956230888896230199883889919917458858899627145302188888302188888503218888830218888088354098098409809854884881450880885088038884538838835888174588588488745883588848827145388388508808853488843883881458858845885881748887488806721345026888802688885026888802688884588588914588588921453883885388388914889271458388358889199714889199672130488883488818821388818827188188188370621542310768887880978801788918810388830988999154218388899921546230888388999914589996215430218888899543098899154899548992145388995438899148948960215472318888999915489992154088995438899158954899021991992145899548991848906721543026888889991548999215438899915899721543889991489921991996721458995388918821489589188271489489188718889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107200.mids PN4.CrossLeaf.Archive.CrossStrict5107200.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107200.numeric) 186 70) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107456.mids PN4.CrossLeaf.Archive.CrossStrict5107456.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107456.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107712.mids PN4.CrossLeaf.Archive.CrossStrict5107712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107712.numeric) 0 33)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1106 140)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11498
namespace PN4.BankArchive.Chunk11499
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12475118; DFS class starts [5107745, 1066206, 63719]; lengths [242, 54, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987133196405616819539399780008493155447515581007872
private noncomputable def shape : Shape := (BankGlue.unpackShape 591 0x245306712354067888806788884067888807688880548848883458805888048883254884808854884882488488123458858848834858883245885884882881723548848858835848882948872358488835888293886712348888328881238883288871288288129880167298298729886738987886718881883076125340768888948995430888995324894892889125348989458995324898896125438899548995324898891294895298967123589838832589881258983589871238883288812982980176298298629829867358998788671888188945302671348883488814883887188188167888678878826718887881868806278818828868830267145899548991489589714894891881678878867489878826718887881868806721888288278886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107712.mids PN4.CrossLeaf.Archive.CrossStrict5107712.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107712.numeric) 33 223) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 0 19))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1246 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11499
namespace PN4.BankArchive.Chunk11500
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12475709; DFS class starts [5107987, 1066260, 63719]; lengths [21, 19, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685755931304987133196405616819539399780008493876034451076562944
private noncomputable def shape : Shape := (BankGlue.unpackShape 79 0x0945231096788788910989309671898189096882310967388878891098930967189189189096889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 19 21)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1300 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11500
namespace PN4.BankArchive.Chunk11501
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12475788; DFS class starts [5108008, 1066279, 63719]; lengths [82, 110, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607661099587240384153513581736579959238277401474761465954058240
private noncomputable def shape : Shape := (BankGlue.unpackShape 383 0x10245731609294958896094295982959890199162989638989731096295489990965429899901991652989965898994573602199199214894881880219919921981980621991992199862188828897360219919921589589188201991981909806219919921998621888288992453706129829896188990716888978937061298548999618899071688897899453072618881889728890768898370261888188288907688989094523170989910989370989098237109899098370968890989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 40 82)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1319 110)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11501
namespace PN4.BankArchive.Chunk11502
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12476171; DFS class starts [5108090, 1066389, 63719]; lengths [80, 127, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053410495616841508217970319607061905098664158611278052986994688
private noncomputable def shape : Shape := (BankGlue.unpackShape 413 0x17024563109729589970929588910972989097389896317092945999970952999901991729897389899456302719919971991992714985881991878802719919971998278889632701991489489019919807199199718819807219919921991992788788992453601729897298912987899061788896893601729897589917897899061788896899453602788889068983062718881889628890628898909294536078989088376088990889709425361098991893160989918953609896893609890989094295367999836789989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 122 80)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1429 127)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11502
namespace PN4.BankArchive.Chunk11503
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12476584; DFS class starts [5108170, 1066516, 63719]; lengths [44, 75, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(12288,16384),(8192,12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546318707445848169207183545388932970529026661097294576762880
private noncomputable def shape : Shape := (BankGlue.unpackShape 237 0x107629453067291891298972982986729882989306729189129897291892986729887889929453061999689930672982989689996429530761991999768899370619929868899996729453068889306888994295389389972945838992945889096745293098929309899452982989742958894295889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 202 44)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1556 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11503
namespace PN4.BankArchive.Chunk11504
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12476821; DFS class starts [5108214, 1066591, 63719]; lengths [0, 1, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(12288,16384),(12288,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711032290620543262301634987352428449411602583800762089472
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1631 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11504
namespace PN4.BankArchive.Chunk11505
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12476823; DFS class starts [5108214, 1066592, 63719]; lengths [752, 230, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,12288),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026304218491508793525684512628831204199590863896068096
private noncomputable def shape : Shape := (BankGlue.unpackShape 1963 0x5316702453167088820888670980987098860718918918801898137620888288268880678887883762098828862888670988098531206748887896788806888609724888288092788801267888688912688867888123760488808806898076888688376888068883762098098209882609809868809678884516788867388838817688876388868851608886370988098328881207888688376288828809825431088068880188830128867888188018884310788807888018883102888027888801888451838818388518388183880245712883288897128823888957120988320988098971238883268880989547188918768894789718892453887388953018888371889845885887025463182880889631209882098802888946312882881889631209882098802888954638896188946188918638892543883689843689830689884588588209548388438838809485886709254367098098098098309678880984309768880983096788809854367888688309688098437688189098309189098092543709898309884370988837098909845789788537888378887092543689836098884360988836098885438838843883688809254838843883885488488607125430618986880688830618918968806888430671898189188068883012688891880688845608886018983885063888803189838891245078987038889503789880738893885480884808891724538830888538838845885882458858848588724538838853883884583885882458858845885880712546893689843689830689885488486899199172458858848824588848872458858845888245885884883716025471632888388362888688123888326888288123760888688076888788736888388372609809868826098868809768889541768887638888172388887328809838892453178870888018889531028880728888018889451838895183889205461288388961238883788098994536890889536088989054188186899453889538896092543760988098098309678880989543768880983091890989092543688836098989453889536888916205471288288971238883288899547388973889905478971889945895892094578995789909458958962095473888370988890954788738889209457899538890945895897601254307688189188068883012788891880688894531878808895018938899124530888953088894589589425388953889253889589012453689895306898894568995388991245895894589842589589258958961025473889730888995487899245895894589809245895894589589019912458958948842589825898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5107968.mids PN4.CrossLeaf.Archive.CrossStrict5107968.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5107968.numeric) 246 10) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5108224.mids PN4.CrossLeaf.Archive.CrossStrict5108224.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5108224.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5108480.mids PN4.CrossLeaf.Archive.CrossStrict5108480.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5108480.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5108736.mids PN4.CrossLeaf.Archive.CrossStrict5108736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5108736.numeric) 0 230))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1632 230)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11505
namespace PN4.BankArchive.Chunk11506
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12478786; DFS class starts [5108966, 1066822, 63719]; lengths [292, 130, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(12288,16384),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026304309836754923282025064305479231359320114985975808
private noncomputable def shape : Shape := (BankGlue.unpackShape 843 0x536107245312067488878967888067888688096274888788278880126788789688912688862888312076589868967888076888688209674898788096788801267887896889126888627888288945106288868809368881026888288326098098688098924571093883260988688098971230988098326098880989954109870989941872889972453012886288818801888301268882678888182880188894501838881838892453018880883071889808894588970924530967888098309678880989453096880983091890989092453098098370988098945309883789891072456312098820988021998896312098820980980219988994561838896183889997245360889830689889458892453883889458897092453609888360988894538836888909245388368989458890671245306128892189868806888306128891896188806189889450318988031898388991245037688983883076889808894506888078989971245036898830689889458088991996172453883889458892458894588972453883889458892458894588917245889489245889489724588948924894899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5108736.mids PN4.CrossLeaf.Archive.CrossStrict5108736.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5108736.numeric) 230 26) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5108992.mids PN4.CrossLeaf.Archive.CrossStrict5108992.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5108992.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5109248.mids PN4.CrossLeaf.Archive.CrossStrict5109248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5109248.numeric) 0 10)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1862 130)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11506
namespace PN4.BankArchive.Chunk11507
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12479632; DFS class starts [5109258, 1066952, 63719]; lengths [690, 163, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,12288),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052484996254417080293986006292165594849057647382528
private noncomputable def shape : Shape := (BankGlue.unpackShape 1705 0x2531607294538838853883882543698836908884369883690888453883885308883088872945885882458858845885880724530888379885307988837908884538838853088830888254306818888306188128886880884306878888306188781886880884530188883018888530188883018888724588588458858824538838853883884588588607452982982953883885243883884838824388388483887429588295882458858845885887042538838853883882538831888538838842588588258858802543188831068888843108888310788888453088830888530188883078888245885884588588107642982984298298642982984295882958867488488742988429829876042985884880429829848860458829848804529829858298488316072954388388925436988306988895438830888927954889745895894589589702543798837908889453889537988924589589458958902543068788688088307688688688088945301888895301888892453889538894538895897602945895892945895890425388953889253188895388942589589258958960245388953889548388942589589258958904253108888953088895231088883078888942589589258958910764298298429589298642958929842958929589746589298682986458984298298704629858965895894685896880642985894529895298964884589853106742588588258858824588588458858872458858845885882453883885388388458858867428828824884882745888458884788788067425885882588588245885884588588742588588258388588245388388530888308884538838853883886742588828824588848874258858825888245885884588810746288288628828864288288428828846788788768868874062882886880628828868806428828842882886488488316074258958925898245895894589589472882589872882887042589589258958942589828802453188895388945895894258982589876045288925895894288288045288925895894258982589860245895894589589245898488024530888953088894538895388942589589258981740658928868806288288688064288288425898288468288688740658958968806288288688064288288425898288468288688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5109248.mids PN4.CrossLeaf.Archive.CrossStrict5109248.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5109248.numeric) 10 246) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5109504.mids PN4.CrossLeaf.Archive.CrossStrict5109504.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5109504.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5109760.mids PN4.CrossLeaf.Archive.CrossStrict5109760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5109760.numeric) 0 188)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00520.records PN4.Certificate.Domain.DomainBlock00520.all_ok 1992 56) (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 0 107))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11507
namespace PN4.BankArchive.Chunk11508
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12481337; DFS class starts [5109948, 1067115, 63719]; lengths [231, 89, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(0,5120),(12288,16384),(8192,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152335052576341500546836634537682940192754578308737290240
private noncomputable def shape : Shape := (BankGlue.unpackShape 639 0x253106729453883889245369088830691888894530888308889724530791888837901888894530888308889245306128887188188688018883071288861881886880889453021888883021888889627945889745889458897245388894588924538838894588976402953883882958890425318883188853788838894258858896042531888318885388388942588588904253107888088831078880888530788883078888942538885889107642989294896429892945889674894897489429897064298942989468890645889452988964894899531072645889458896489489624588948924538838894588926748948974894897468896887064258858894258858894628828890642588588924530888308889458896248948924588948907164892489864894891642889248986428894288917489684897489468899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5109760.mids PN4.CrossLeaf.Archive.CrossStrict5109760.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5109760.numeric) 188 68) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110016.mids PN4.CrossLeaf.Archive.CrossStrict5110016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110016.numeric) 0 163))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 107 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11508
namespace PN4.BankArchive.Chunk11509
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12481977; DFS class starts [5110179, 1067204, 63719]; lengths [554, 151, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(8192,16384),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899559078254322680095807487701371868418492706534215680
private noncomputable def shape : Shape := (BankGlue.unpackShape 1409 0x45317602453698836988536908883690888543883884388308882458858845885880254307688688788830768188688788088430678878878808830768188688788088543078888301888843078888301888824538837888538830888458388588062945885882453078988378985307898837088985438838843883088862948824588588458858867025438838843883885483884388388245885884588588029458858829488702543068888301688888430188883017888885430788883078888430688883078888245838858388458388588024538838853883789854388388438838824588588458858810764588298294588588642985882948876488429829864884880674588298429829874582982984588588764884588864884883716025436988369088895438830888925488945895890254307688878808830768188688788088954307888088301888892453788895308889453889589605243883884388388942589589528890542370888830788882301788888307888894253889538895238889160529488952989025437898378989543883889254889458958960542982989529488905423883882388388945288952889071645298958942958929589645895894529895298916458958945298958964589589458958917645898429829864884298876458984589864884589853076124530698883069888945308883088894253883698853883889124530768188688788088307618818868878808894530188883018788889425301788888301788888530788883078888916295489489245307898830789889453088830888965429894298945230888388237898388917624588945889245308883889458896294892458894588976425885889425885889652948942989425885889017642989429588964588942989764588945889645889458891764894298964894897648948964894899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110016.mids PN4.CrossLeaf.Archive.CrossStrict5110016.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110016.numeric) 163 93) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110272.mids PN4.CrossLeaf.Archive.CrossStrict5110272.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110272.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110528.mids PN4.CrossLeaf.Archive.CrossStrict5110528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110528.numeric) 0 205)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 196 151)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11509
namespace PN4.BankArchive.Chunk11510
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12483386; DFS class starts [5110733, 1067355, 63719]; lengths [339, 71, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899559078254322680095807492653207583423739720454131712
private noncomputable def shape : Shape := (BankGlue.unpackShape 819 0x453170624588588488245388318885388388458858862488824588848806258488488245885884886288248887062548848845885882453088830888530888308884583885838862488488245885884588806245885884882548848854884886248882488488107642882884288288648824888764884886848807642882884288288624888248848876488488628828831706245895894589589245318889531888945895896248848824589589488062548894882458958948862488824888706254889548892453088895308889453889538896245895894882458958945898062548895892548895488962589488245898488170642882884258982886488428880642888248848864884887064288288425898288648842888064288589428828864884885310762458894892453883889458892645889458896489489726489489688264894896880762458894588924530888308889458892645889458388964588945889762489489245889489264894896848910764288924898648924898768288688076428894288964288942889746889684899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110528.mids PN4.CrossLeaf.Archive.CrossStrict5110528.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110528.numeric) 205 51) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5110784.mids PN4.CrossLeaf.Archive.CrossStrict5110784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5110784.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111040.mids PN4.CrossLeaf.Archive.CrossStrict5111040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111040.numeric) 0 32)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 347 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11510
namespace PN4.BankArchive.Chunk11511
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12484207; DFS class starts [5111072, 1067426, 63719]; lengths [702, 158, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(0,5120),(8192,12288),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797716577292863691603393712217831138388929853542400
private noncomputable def shape : Shape := (BankGlue.unpackShape 1719 0x253617025436898307968988437988379068988453883885308883088824588538838845885880254360788807888830617888188688088430678878868808830678188188688068884536088883068888530628888830628888824538838853883088845838858870425388388538838825318883188853883788842588588258858802453168888316888853106888883106888688845368883688853068888306888842583885882538838858810729458858825436898360889843689836088985483884388388729488245885884588588705294884298298458829804258388583882538838853883884258858825885881607294882945885887429829842982980729488294887488488670458858848804529829829588429829807458858842982987488488361702543798837908889453889538894258958925895890245306788788688078889530678188188688068889453078888953067888889425368889538892538895897045236898388952318883889425895892589589045236188188688360888895236188188836088889425388953889523888917042958952989429589298042536188989538892536088989538894258958925895897045298952989452989589045238838895238838894528895288967104295895298942988045895894589810429589295894298298045298952989458958917045895894880429589529894298870458958948804589589488536107245885884588588245388318885388388458858827458884588588478878807425838853888253883885882453688830888530888308884538838853883887425885882588842588588258881027458858845885887488458882748848847888074258858825888245885884588588472882887288288610742882884258882884788788074288288425888288748842888107288248884288807488428884788836170425895892589589425898288024530888953889458958942589825898704528895288942589828804253088895388925308889538894258958925898071425898258984528895288912458958945898425895892589589147288288278887428828842589828867140288802888405898058981042589828842888042589589288428880714288845898142882884288288417887881788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111040.mids PN4.CrossLeaf.Archive.CrossStrict5111040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111040.numeric) 32 224) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111296.mids PN4.CrossLeaf.Archive.CrossStrict5111296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111296.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111552.mids PN4.CrossLeaf.Archive.CrossStrict5111552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111552.numeric) 0 222)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 418 158)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11511
namespace PN4.BankArchive.Chunk11512
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12485926; DFS class starts [5111774, 1067584, 63719]; lengths [226, 93, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(0,5120),(12288,16384),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797807922538993447943945388865858298118180943450112
private noncomputable def shape : Shape := (BankGlue.unpackShape 637 0x2536107245307968988379068988945308883088892453061288788188618880688830671881881288867888068889453026888883026888889724538838894588924530888388945889704253188831888530888378889425885889042531068880888310688868885306888830688889425388388588910729458892453608898306188988945388388927945889748948907452982989425368983885388388974298924588948910672948929458897294892948967298298729829860745889452982989748948907458894298974894899536102745889453883889748945889274894897848907245889458892453088830888945838897248948924588948901274588945889748948972458894892458894891247889489274894894890671248984891248984288912788788728828861782887848912887889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111552.mids PN4.CrossLeaf.Archive.CrossStrict5111552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111552.numeric) 222 34) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111808.mids PN4.CrossLeaf.Archive.CrossStrict5111808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111808.numeric) 0 192))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 576 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11512
namespace PN4.BankArchive.Chunk11513
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12486564; DFS class starts [5112000, 1067677, 63719]; lengths [585, 178, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(8192,16384),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026304309835361126707116895407297533962032578740375552
private noncomputable def shape : Shape := (BankGlue.unpackShape 1525 0x4536701254306788788688830671888788688088430768868878808830671888188788068885430188883026888884301888088302788888245310888831088688853016888883016888884530688883068888530688883068888124538830888538830888458388588425388388583882538838858801245307898830789885307898830789884538838853883088824530888308885308883088845388308885388308881245885884588588245885884588588017254368983608898436088983068988543883884368983088829458388588724538838853883884538838853883882945838858817245838858845885882948874258858825888429829801672945885882948872948829488674529829829842982987429829842982986714298298429881488488174298848874884883176024530768818878808895307618881887880188894530788808895302788888942530888953889253088895890425360889895368989253061889889530888942538895892589589062543789837088989453889537898942953889295896425895892589589429589298670452316886881883068888952310688868883068888945238838895238889054237898388237898388945288952889074523883889523883889452938895298974528895288945298952989017642958929589429589298642958952989429589298674529895298945298958974589589458958917642982984298846298298688674589589458987488488530671245306718818871888688068883067188188718886788806888945302688888302688888942530168888830168888853068888306888891245307689988307689988945308883088894253088830888530888308889172453608898306188988945388388929458897425388388538838894295889671245308883088894588924538838894588912458894588942588588917245889489294897245889489294890167294588942989729489294896745298894588974298942989671298489148948917298298748989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5111808.mids PN4.CrossLeaf.Archive.CrossStrict5111808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5111808.numeric) 192 64) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112064.mids PN4.CrossLeaf.Archive.CrossStrict5112064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112064.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112320.mids PN4.CrossLeaf.Archive.CrossStrict5112320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112320.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112576.mids PN4.CrossLeaf.Archive.CrossStrict5112576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112576.numeric) 0 9))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 669 178)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11513
namespace PN4.BankArchive.Chunk11514
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12488089; DFS class starts [5112585, 1067855, 63719]; lengths [354, 67, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(8192,16384),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038546711026304309835361126707116900359133248967279592660291584
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x4531670245388318885388308884588588245885884880245885884882488807245885884882458884887248882488867024530888306888853088830688884538838853883882458858845888024583885838845885882458884880724588588458858824588588488724884882488861072458884882488874882880742588828824884887428882880172488828872488488288172888748883176024531888953088894589589245895894880245895894589842882880264589589458958964884886248882488867024530888953088894538895388942589589258980245895388945895892458984880742589589258958924589589488742589828842882886170425898288428880248848848870425895892884288804288288488071428828842882881248884288874188188148848853610724538838894588924588948972489489248980724530888306888894583889245388388945889724588948924894890127458894897489872458894892458894891724898288724898248980617248982489872489489248981728828872882886172888748928817887889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112576.mids PN4.CrossLeaf.Archive.CrossStrict5112576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112576.numeric) 9 247) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112832.mids PN4.CrossLeaf.Archive.CrossStrict5112832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112832.numeric) 0 107))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 847 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11514
namespace PN4.BankArchive.Chunk11515
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12488930; DFS class starts [5112939, 1067922, 63719]; lengths [492, 320, 0]. -/
def input : Box := [(0,8192),(0,5120),(0,8192),(5120,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593192927139970006285709883713425440117635275932685463376117760
private noncomputable def shape : Shape := (BankGlue.unpackShape 1623 0x076429537016942958829588914629829868298462982986880164295088088295884295389389295088088916429858842982986429829842982989370169452989529899146589589685894658958968801645298952989452938995298991645895894529892986458958945895899529307169294899164295889429588997164894896489489164298942989648942989994295307612945885889199612945838958088912945888967142982984298814298298429829871298488129842988937061452989529899199614589298458981488488061429538992958991294589589961429589298452989589142982984298895293071629489996129458899129489971629829864892986129489429891298298996429503176429508885298298429508808829580886954298298294889931764298588429829864588588429858876429829845885886458858842985889307165429829894529088952989915692948899176458958942982986548894298589764589589458958964589589458958995293017645298298942958896945298298991764588942989645889458894765885886588588999429536017294580885882954884889172948829488742982984298298017294889917298298742988298930671294508895899129548899172945895899967142982984298589142982984298589174298298429829874298298429889529306172945889429588991729489996172948942989742989429891729829872982989967452937140688808840688808810468868848804688688488929317406888088046886884887406888088046886884889529370148948918801688688188994295310746886886488488748868807468868864884887488688931074688688468868874884880746886886488488746888488952930147868894687889178846889997429536710488848810488804888017887881488488936714088840888014884881880718814884884788895293067188188178878867881889942953601748848874884881788788017887881788788936017488488748848871881880147888748848847888952930617887881788788618818899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5112832.mids PN4.CrossLeaf.Archive.CrossStrict5112832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5112832.numeric) 107 149) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113088.mids PN4.CrossLeaf.Archive.CrossStrict5113088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113088.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113344.mids PN4.CrossLeaf.Archive.CrossStrict5113344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113344.numeric) 0 87)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 914 320)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11515
namespace PN4.BankArchive.Chunk11516
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12490554; DFS class starts [5113431, 1068242, 63719]; lengths [558, 398, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,8192),(0,5120),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593192927139970006285709857128459876227244785889239183734620160
private noncomputable def shape : Shape := (BankGlue.unpackShape 1911 0x670945231764095880929588094258858852882886094582885288288094528828852882889174609809860980986409809809429889371609428588258880942588588258889610942588588258889109425885882588588971460980980968891096488428889231764092958909298409258958909528896094258958952889094528895288991746098098609809846092980929809688937109462882589589628825898916092458958948809425895892589589971460980928809688910946828868895231764092989409258858896094258858890945288288991746098098964098909489937164092889094288991096428894258889971094688991094688999094253160974528828825885882945888709452882885288288094258858852882889109764884298864884889371609452889528890945288952889910965429829895428828899170946298298685890946298589688953176092584885880924588588458858809625885882458858858891097648842888628828893176092458958948809425895892589589096258958924589589488917094628828868809648842888952310976458894528828896548948954288942889910976489489648948993109762489489425888962489489245889489909167489489748948999709452361709452882885288288094528828852882889170945885880945885889617409809809429889170948809488936710945288288258889091425885882588588910974588288428828896714098098910942888910947887889236170945288952889094528895288991709458958909458958996174098098094589891740980980948893671094528895899109452889528899170945895890945895899671409809891094589891709488094889523167094528828890945288288909745889458899167098094890978893671094288990914258889909174288942889967109890914899091788990945236170945288288528828809425885885288288910974588588429829896109742988488910974884889367109245885884588588910924588588488970914288288910924888961709428880948890917488892361709452388895288909452889528899109745895894589589961709458980945898910947887889367109425895895288990914258985288991097458958942885899670914288890914889109748848895236109745288288945288899109745889458899610974894899109788936091742588588924588948990917248948924898960917489489909178899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113344.mids PN4.CrossLeaf.Archive.CrossStrict5113344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113344.numeric) 87 169) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113600.mids PN4.CrossLeaf.Archive.CrossStrict5113600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113600.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113856.mids PN4.CrossLeaf.Archive.CrossStrict5113856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113856.numeric) 0 133)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 1234 398)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11516
namespace PN4.BankArchive.Chunk11517
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12492465; DFS class starts [5113989, 1068640, 63719]; lengths [52, 84, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,8192),(5120,10240),(8192,16384),(8192,16384),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593192927139970006285709883713425440117635277373859334367232000
private noncomputable def shape : Shape := (BankGlue.unpackShape 271 0x7640929537146098809891460980980989937146809809891409809899092953714899109899909452936714889140988914788098992936714098891409809891748809899529316780980989996094295310974886889931097468886889929531094688999909452936109788910978899293671098909418981094889952936091890918999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113856.mids PN4.CrossLeaf.Archive.CrossStrict5113856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113856.numeric) 133 52)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 1632 84)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11517
namespace PN4.BankArchive.Chunk11518
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12492742; DFS class starts [5114041, 1068724, 63719]; lengths [719, 203, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(0,5120),(0,4096),(0,8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611367685362757557651921388010400496993580852911526046089216
private noncomputable def shape : Shape := (BankGlue.unpackShape 1843 0x5137692405885880588588405179879818857987980579188798581886204588588458858804513828838838188513886983818845381883885488388204528188852888458858804513287882878832882878813828838851783887883878845328188281883818854388838876942053818838288538838805793128881498498379188791286988579384983798791880257988579148887938488258857987986240531881288838188538188382880538179883818853883884053169288698169279879098697828831288812698697986928853169881697886978831881028886980513798796928837887869831798788179286987698698574388838418883088748808824053281882188178878838281885382818838288053288782883828788538788388405312788768868827887868817248846886882684886088408887286882688684883128788288127887688685882788785885371881288871488288128088286883128881078880288805731881488488312882881428688288428883718818871488812848828857438883840888378878088367925409809809488450980918950980987254098098094884095885098098245098098509809845091388909189095189876942509388098509179890918952098098209809862540980984098098450916989091388950916989091388924095388850938809840951386889138890951387889138893167925048848388403883880388388045381883818853883884538838188538838872540880880488481884503888038880581885188188250488488408808188054388388418884538818851881886709594291992918942095838850918909189250980938809518918974092581895885209809809288420958850918909189250980980951891891674290959396985929091798798205438188382884381883818854381883884381883818804531881287982878831881798788531881792887883816986984531881088831881788853188078883808874205386886885688688053798679879863879879856388798638882057986885188618880579688679885679886188820543818838688418868845388688568868805431881628828868837886788788461881886388388453188618886188856388188688675294909199294091890918924509189091895091890918909451388913889513889189720954884868845091890980957983882409588095880954138891894189189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5113856.mids PN4.CrossLeaf.Archive.CrossStrict5113856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5113856.numeric) 185 71) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5114112.mids PN4.CrossLeaf.Archive.CrossStrict5114112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5114112.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5114368.mids PN4.CrossLeaf.Archive.CrossStrict5114368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5114368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5114624.mids PN4.CrossLeaf.Archive.CrossStrict5114624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5114624.numeric) 0 136))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 1716 203)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11518
namespace PN4.BankArchive.Chunk11519
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12494588; DFS class starts [5114760, 1068927, 63719]; lengths [278, 61, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(0,2560),(0,4096),(0,4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610975366504295890104168358891497120519559702296717781123072
private noncomputable def shape : Shape := (BankGlue.unpackShape 677 0x76094592938188529798297984052179384987938817936984987938821793887981793887938852793818879108838827938879188025791488879188579148887913888527987948827987908860452136979869798693881693798798693878821386983881369869798386985213698798697881697986938821386983881369869838698452138698698691388388231881881386983885214886981088698238188138838804521376886828876288488628828088376886887688682881376808860880887609848860880488836788788768868488213687887688688368878813678878876886883688768868852174388834884887488384881743888348846888748838488213788788387881738838088738838845231786887881780887868817038883088068883786887088688231881788813088078883688088524783887884781887882038880188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5114624.mids PN4.CrossLeaf.Archive.CrossStrict5114624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5114624.numeric) 136 120) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5114880.mids PN4.CrossLeaf.Archive.CrossStrict5114880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5114880.numeric) 0 158))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00521.records PN4.Certificate.Domain.DomainBlock00521.all_ok 1919 61)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11519
