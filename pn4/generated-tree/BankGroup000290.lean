import CrossFrames4182016
import CrossFrames4184064
import CrossFrames4186112
import CrossFrames4188160
import CrossFrames4190208
import DomainBlock00395
import DomainBlock00396
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData054
namespace PN4.BankArchive.Chunk9280
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10094901; DFS class starts [4182823, 809011, 55693]; lengths [200, 48, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(8192,10240),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763134308957730023476433992544856812483456819806208
private noncomputable def shape : Shape := (BankGlue.unpackShape 495 0x517634205885880588820514837888483881487688848388518814888051881288858188429088290588588324058880568961889588408805885884298290588836240588805789718895884088058858829094886429829088429829098732640980958840980986480984886294882983264098098964880982968817436250888588258808865298298529886325014876888483884818804813888488051488818851888295088088320561889858805885882950888364258858825071889808805885884298290984652988588629508882958873264588509809848098648588480982964884883264588509889648848829688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4182784.mids PN4.CrossLeaf.Archive.CrossStrict4182784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4182784.numeric) 39 200)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 51 48)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9280
namespace PN4.BankArchive.Chunk9281
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10095397; DFS class starts [4183023, 809059, 55693]; lengths [658, 197, 13]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(-12288,-10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753773521333949147806925033227234591293367193740442863681536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1735 0x176324051763482884858834828883648288488688237688897388814763288838836888763205888088298320888298632088829832988234788760988689976388838851760488808806888276888788140788788076288868876886882764888688788051736520888240880188804888528824808848865298294885829836528824808808852982985688629829823765848098584886584889937658886887688817632405188a584818850a1a288a4058188588051a8a51881a82945808850188810389298088324058689588056a9a56896a94058880581689858829458850880883624058789588057a9a57897a940588805817898588294098098629458850881088829485809823764095885091890912889409850980986409850980989973640981098948109896148891893648109894886885170625848858825888268868802658886882688827605888088068887688810762435889530889301288889438835885882438935889483882643895389389483996483884887263488938963883882638939963888276043893588948389048389806348894886887063888688068880451276886887882788812764838884868878827888512763588838863883887688827388881276304858848848158883048884886304888488309887638838863888276388838878845120888812068888851207888828812076488868867888068882078888294501389812988013298981298850132989389129880132989329891293892983204561378982889614388738892399895613758298958789329829896173294809829488923993789894561889610888956107888288961072488828872888270888890451689816288985162388898162738898926898458188516888162088888295408801881884018880136899816888362045713298828897143883298823998957132958858298239989713296098929648892399368989457188971088895710288828897102648886882688820688889045188172889851728898172638898978945818851881728888290945885818862940581885885018818801789817888294095885098098237640951288912788890951276888891276098868878890945818951891268989640958809518917899993760914858890948860914889098761548848891588961488914889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4182784.mids PN4.CrossLeaf.Archive.CrossStrict4182784.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4182784.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4183040.mids PN4.CrossLeaf.Archive.CrossStrict4183040.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4183040.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4183296.mids PN4.CrossLeaf.Archive.CrossStrict4183296.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4183296.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4183552.mids PN4.CrossLeaf.Archive.CrossStrict4183552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4183552.numeric) 0 129))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 99 197)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 397 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9281
namespace PN4.BankArchive.Chunk9282
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10097134; DFS class starts [4183681, 809256, 55706]; lengths [711, 184, 31]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(0,1184)]
private def inputKey : Nat := 31040410953507078707743059515455719311744337193955635425401674573131561320448
private noncomputable def shape : Shape := (BankGlue.unpackShape 1851 0x632405147632888388368887632058880882983208882983620888298629829843278887882376098868997368883881437688878873625888288658883628886884328883276888788729885146078880880672882887288867882882468867887880487888146886078828807888248788487880517632405aa548a48aa4051881885880a15aa2588842950881088829105a3a95298298035889588234056896895880a56a96a9943058880883015aa5885188188015888158886324057897895880a75aa9405888017a95881758888294588105885880882399340980958840980982736409158890915aa9409809158899364098091758899997364098109894809864812989488364810989488648881743625048a808850888250888588629588529886325a0a48a50a12a880128888295103898088108883250a61889061889850168988088295108888364250888588250a71889071889850178988088294588509884629829862951088882958823764509885091288909845885098098645885098098997364851098984858864818948836485884886885107624358893501a818801a288188943883258881588824389356896899483886243893758899483882483994838826743893058889483897348893996738838873888276043893158889483890483894886048389488048399807648886887688810762458853018889389485388824853898485886245885389848588248588488267483894838974838948867388488738882760458853898483890485888604838980488807648886887688804512478876388868874888274888812487688848824888512763408801258888188418810888304818848848188634801888481883098488763088838863888273618986883688878812764358883058885884388308886438830888483887648388488648882736888388788451204868888288124808888512076483884886886788806888207888812076488868867888078882078888294501329898129880138981298851032978892938903298929801329893891293892983240561478973889482788896148789482889561480882889614888905617329480982948689927399399738839896173294809848298923997388895610724839948828827888207888088961072488828827888270888890451628898168985162730988978992689816274889892689845168881885162088888162088888294501881880188850136899816298980136899816888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4183552.mids PN4.CrossLeaf.Archive.CrossStrict4183552.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4183552.numeric) 129 127) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4183808.mids PN4.CrossLeaf.Archive.CrossStrict4183808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4183808.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184064.mids PN4.CrossLeaf.Archive.CrossStrict4184064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184064.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184320.mids PN4.CrossLeaf.Archive.CrossStrict4184320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184320.numeric) 0 72))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 296 184)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 410 31)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9282
namespace PN4.BankArchive.Chunk9283
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10098985; DFS class starts [4184392, 809440, 55737]; lengths [105, 50, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(1184,2368)]
private def inputKey : Nat := 33132389798781539660327200642081197865726795714235364559855473942136558206976
private noncomputable def shape : Shape := (BankGlue.unpackShape 309 0x362405714388368929823998971483298848388957148088897148889057132964809892964889239936898971364298295889468962989239936898957102648886882688826088889712604888088068882688894051728898178985188805172638898972889172648898978951720888881728888290945885188188629450188808850173899817888017389981788829450980985098098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184320.mids PN4.CrossLeaf.Archive.CrossStrict4184320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184320.numeric) 72 105)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 480 50)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9283
namespace PN4.BankArchive.Chunk9284
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10099294; DFS class starts [4184497, 809490, 55737]; lengths [51, 38, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,2560),(10240,12288),(-10240,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969683756335334834484078127856368271818016608929770913792
private noncomputable def shape : Shape := (BankGlue.unpackShape 177 0x273640951278889124888909512760980986098878891276098868878894095189809516288991628899936450918909809517288991789999736094588158890948189614588588914858893640980980948864815889488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184320.mids PN4.CrossLeaf.Archive.CrossStrict4184320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184320.numeric) 177 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 530 38)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9284
namespace PN4.BankArchive.Chunk9285
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10099471; DFS class starts [4184548, 809528, 55737]; lengths [426, 83, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(0,2560),(8192,12288),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763179980883896614192627857695879196327821201917952
private noncomputable def shape : Shape := (BankGlue.unpackShape 1017 0x451672430889035889389304888048883024888288290887302488488288290883029880298872630488893088963088838826308893996388388167324088058880485888429829088243893058889304888488730248588488288408829088302988482982764389305888930488896438930889399763088838863883885176203450178888107888028885017288828813888013278882978827688881382982889345885803888930458188518812088884880458851881298848588203458689560889601888993485889304588588804858848862304587895708897018889584889304588588588048588488239930488804888276034581885188120888893485889034588588934889603485889348890399399760314888188388308808863088088388162730451064888820888014868881885012367888936886882678838938813829823898012638938938688267888813829828845885038880388893045718897895710288828897102888894588588973045188851203888881208888485880451888512988129884588588304588518884880458858848872304568985601388889601888948588930458852888488045885884882399304858880488827603451888512088881208888934858890345885889348896034588588934889039939976034884883883048880886308808830888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184320.mids PN4.CrossLeaf.Archive.CrossStrict4184320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184320.numeric) 228 28) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184576.mids PN4.CrossLeaf.Archive.CrossStrict4184576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184576.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184832.mids PN4.CrossLeaf.Archive.CrossStrict4184832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184832.numeric) 0 142)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 568 83)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9285
namespace PN4.BankArchive.Chunk9286
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10100488; DFS class starts [4184974, 809611, 55737]; lengths [342, 12, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(0,2560),(8192,12288),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763179980883896614192630333613736698951328161873920
private noncomputable def shape : Shape := (BankGlue.unpackShape 707 0x04512763048188488480883088488630488848830988763088838863883882763883883688878812763480588848588438830885886348088488309848876308883886388388273688688368887885127630415888152882688858841588858188015488488588148588830458858848588015888588630418858848588014888488309488098673018881088830888730888388273609886883688688768881276304518818815278882788858845885188188450880881058858808830458815888485880148884886304588158884858840880188830948840980986730148888108883088088730880883098827360980986883609886887688845126730880883883788788368868827688688388123670888088760888688368868827388388388512306748887886788867048880887088830688867888267388838838812306748848878867888670488808870880883068886088088230788876888388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4184832.mids PN4.CrossLeaf.Archive.CrossStrict4184832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4184832.numeric) 142 114) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185088.mids PN4.CrossLeaf.Archive.CrossStrict4185088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185088.numeric) 0 228))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 651 12)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9286
namespace PN4.BankArchive.Chunk9287
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10101195; DFS class starts [4185316, 809623, 55737]; lengths [31, 32, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(2560,5120),(8192,12288),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763179980883909906675412278771203509398446316470272
private noncomputable def shape : Shape := (BankGlue.unpackShape 125 0x29450137298298932989172968829829801372982989329891729688298298051329768889329891329768868893298951293678889298129763898389298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185088.mids PN4.CrossLeaf.Archive.CrossStrict4185088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185088.numeric) 228 28) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185344.mids PN4.CrossLeaf.Archive.CrossStrict4185344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185344.numeric) 0 3))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 663 32)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9287
namespace PN4.BankArchive.Chunk9288
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10101320; DFS class starts [4185347, 809655, 55737]; lengths [143, 143, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(2368,4736),(0,2368)]
private def inputKey : Nat := 33132357879178839316080744135795771403133212127292035697519576928909906690048
private noncomputable def shape : Shape := (BankGlue.unpackShape 571 0x3204516732909842982989967329829839298916734298290984829899673298298392989516372909485999729509809999623993709897889167329094859829548099488996329709897298298945617302988088390887208882088896173029880488839088723998288956170239938832982983902988270399399039987388896173029488298290883929088270399399039987388398904516273889388926788981627309889388926788985162730980989738899263889816273098588973889926788985416238889268981623088088388926898416328828892689816230880883889263889829045163298993891637899938951362989932989163298993689954162989298162989298416729889689162989298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185344.mids PN4.CrossLeaf.Archive.CrossStrict4185344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185344.numeric) 3 143)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 695 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9288
namespace PN4.BankArchive.Chunk9289
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10101891; DFS class starts [4185490, 809798, 55737]; lengths [141, 143, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(0,4736),(2368,4736)]
private def inputKey : Nat := 37316315569727746357072116993386679747948775012097420636049483176086173925376
private noncomputable def shape : Shape := (BankGlue.unpackShape 567 0x362045173629098962948899732968929891736294809896482989973296892989517329609488962940985889972399360989688917362940980958896294588588997329648892968894571623993883908826399868891762483993883929897263998688957162399308808839298263993996388891762399304888088239939897263993996388890451726388968997288917263889689972889517236098960989638899723888917263098488963889972388894517238889789172688897895172308868838892789817236886883889278982909541768998167899849167388998629405173899817389985173899817389980517329899389173298993895172989789172989789290954178981789841789816898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185344.mids PN4.CrossLeaf.Archive.CrossStrict4185344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185344.numeric) 146 110) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185600.mids PN4.CrossLeaf.Archive.CrossStrict4185600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185600.numeric) 0 31))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 838 143)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9289
namespace PN4.BankArchive.Chunk9290
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10102458; DFS class starts [4185631, 809941, 55737]; lengths [84, 83, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,5120),(8192,12288),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221894953685463339839339428059974568509672599339008
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x372609451276389389638987688891276389389638987688895127630989309896309893997688688912763098930989630989399768868890945162788899162788899512673998968991267399896899609541288912889412889128890945189851891892645091728899091726888990951726888991726399889996095488488095488488729645091890918909518918945098098095882960945885884509809809588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185600.mids PN4.CrossLeaf.Archive.CrossStrict4185600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185600.numeric) 31 84)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 981 83)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9290
namespace PN4.BankArchive.Chunk9291
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10102799; DFS class starts [4185715, 810024, 55737]; lengths [314, 278, 20]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(-12288,-10240),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753773521333994820429989911397510429617380773605068408635392
private noncomputable def shape : Shape := (BankGlue.unpackShape 1223 0x13762590417362a50a14a924898a250a46a99a05146899489a514898416a8896295103a9489038948910a4298940a892951038980881034899489038948932650a74a99a9605147899489a51788841788890954894892965103898088104789948940889510988109489098237651094a991a95109489910946899965091789909148999937610958288910958896150980989109897615829891588961588918994107265340188899340a13888995348993460188899963520888241889188518814898358248985818826537489993470889995399399653883489188358858827635804898935889635889399763588588388368868827063514898148989358148989635889389063581489893996389807613888388638887688688905914276305124898812a8858124898851088810248988830581248988588581088863058128885885810888309858188763088838863883889423761098986887688838895941207638838863888378878806888207888892590461372909598929758689923993718997889946102758399399738882739987882073998788088990594162370989789388926388989594126088888926059471329609588929658719899239936898995947102658399399638882688388206399880889996059147236098968968999472889959417208888890959417888976295914032978892938994032989298929594103689962989088962959104378999472988940889295940918892376590914276098098098098995909412689899659091472889999937609159489909159896091598909159897615940989915948996159489915989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185600.mids PN4.CrossLeaf.Archive.CrossStrict4185600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185600.numeric) 115 141) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185856.mids PN4.CrossLeaf.Archive.CrossStrict4185856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185856.numeric) 0 173))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1064 278)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 441 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9291
namespace PN4.BankArchive.Chunk9292
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10104028; DFS class starts [4186029, 810302, 55757]; lengths [261, 226, 130]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(-10240,-8192),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358775982527023521056765593474776421413783910382629550047232
private noncomputable def shape : Shape := (BankGlue.unpackShape 1233 0x541762a3a140a295389389a403a9298290a823a9301a4aa416a58826a881a2a814036a996298803a96298298403298929803a9298632a04aa417a288278881a2a82914073a997588803a972985884038929803a92983290941758888176a8882914095880976899409809823761a909146a9a9610947a9a99937610924aa89109248889610948891098976129488912989614889148891672a3a41a290a598932a0a41a2a89294103a9597a803a92989327a970a41a2a8909416598928897294103a9629859803a929892941096789809892367a1094a99741a99993671094a991094899710948991098967142989914298997142989914899416732a0a5a41a8a295410a2980a2981a0a29841038929808810a29803898325a40a7a90a7a9054aa4178981a7895417a881a848178882954107898088103a972988088410888108887325a04aa46a96a9054aa4168981a85416a881a84861888295410389688088103a9629880884108881088832909548188488295410988109884818823765091a940912889091a95094168991a94098091896540917899091a940980918999376109548889150980989610958895109891896715488488915488897158891588916372a0a5a4aa25a0a4a7a905a4a1a854a1a8417888188729514a0a29840a2980a298140a29803a92984038980882951403a97298803897884088088140880884883270a5a4a6a99705a4a1a854a1a846886880954188848872954106a9688088106898088104884884882954109881098814888236715a094aa915094aa094889751094aa909148899936710952a889109588971095889109896715488488915889715889189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4185856.mids PN4.CrossLeaf.Archive.CrossStrict4185856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4185856.numeric) 173 83) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186112.mids PN4.CrossLeaf.Archive.CrossStrict4186112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186112.numeric) 0 178))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1342 226)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 461 130)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9292
namespace PN4.BankArchive.Chunk9293
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10105261; DFS class starts [4186290, 810528, 55887]; lengths [411, 159, 34]. -/
def input : Box := [(1024,2048),(0,1280),(0,1024),(0,1280),(12288,14336),(-10240,-8192),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358775982527023521056765593474776421413783910382629617157120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1207 0x5410276340a51a2881a288a934650a80a8960a58899634705aa588970a58188993996734210a80881088821a08810888142982984298298342188821088884188178887342588820188881482984883482884882673045838853883884889304858889730488893996730248888148883883788788207631425808858820a8088482889314588268984889631478972889488939967310488889389738939907613288881388861388886738887881026734a9934597a99974360a598999399673420a159881088894129598298934259889415988973420188889416888934288948926734059388899340598899734059889939967348941889384893788748982067341259a5982889934159889973412689889939967341889934899734899399067134894898138887138881886738887884106275340a13888a9430158888930a1889534701888970a8994389370889973542088820a88482885418812988481883548288488548848827534601888960a899348689953993997354884885488835885882673548038884889354888973548889399673588548883887388388207635412888120888848188935488488963548848893996735889389738939907613588883886388867388878810627534aa9340a18801a88935407a978970a894078980889735420a8821888428885412988188148883548828854881882753460a8960a8993468989399735488854888358858826735048880488893508889735088893996375888758883788788260735142a8881488893514888897358893890735148888939973893990673188188388738886788788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186112.mids PN4.CrossLeaf.Archive.CrossStrict4186112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186112.numeric) 178 78) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186368.mids PN4.CrossLeaf.Archive.CrossStrict4186368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186624.mids PN4.CrossLeaf.Archive.CrossStrict4186624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186624.numeric) 0 77)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1568 159)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 591 34)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9293
namespace PN4.BankArchive.Chunk9294
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10106468; DFS class starts [4186701, 810687, 55921]; lengths [365, 39, 17]. -/
def input : Box := [(0,2048),(0,1280),(1024,2048),(0,1280),(12288,14336),(-10240,-8192),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358775982527023521056765593474777659372712661694383097135104
private noncomputable def shape : Shape := (BankGlue.unpackShape 841 0x01542763012a48a24888124588a82881042388823a8824858882088830124689689828812488881024888288288630142789827a982881248888104884882883091881098867301888188308887308883882673014a94a9142a892489814023a88259889420888930142a8948914898140889489370142a894894188909188714088948914898673018881088830888730888388426730514aa2a848188514888488154088088480885288830514888488548885148884887305148884885188851088818830958851888673018881883088873088838826730154aa2488825a881524888828815048848808852888301548885881588815488088588370154888588158880987150888588158886730188818830888378878854237610989868876888388236710989189718986788788638884237610989868867888678882367109898788678886881542067321888188388738838836886880678888206732489814898388738838836886788806788884206735885883887388388638838806788882067328818838873888638838806888542078888206788888420688882068888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186624.mids PN4.CrossLeaf.Archive.CrossStrict4186624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186624.numeric) 77 179) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186880.mids PN4.CrossLeaf.Archive.CrossStrict4186880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186880.numeric) 0 186))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1727 39)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block54 PN4.Local.CapBoxData.ok54 625 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9294
namespace PN4.BankArchive.Chunk9295
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10107309; DFS class starts [4187066, 810726, 55938]; lengths [24, 29, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(1280,2560),(12288,14336),(-10240,-8192),(0,1184),(0,1184)]
private def inputKey : Nat := 31040410953020009358775982527023521056772239716168631951446066917942174433280
private noncomputable def shape : Shape := (BankGlue.unpackShape 105 0x291054329688932968894329688932968895429368892936889429368892936889054329893298943298932989542982984298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186880.mids PN4.CrossLeaf.Archive.CrossStrict4186880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186880.numeric) 186 24)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1766 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9295
namespace PN4.BankArchive.Chunk9296
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10107414; DFS class starts [4187090, 810755, 55938]; lengths [137, 134, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(0,1184),(1184,2368)]
private def inputKey : Nat := 33132389798294470311360123653648999610754698135036313067641514167210914889728
private noncomputable def shape : Shape := (BankGlue.unpackShape 541 0x3205471362909748899629741981989923993618996889713629097499996297419899923993610989968894713629094889629548889239936109899688971362909588962957198989329618992968894571026399399638882639986882063998688088971260399399039980648886882603998088068889571026399399638839923993882063993996880688897106239938823998263998688260399808808890154726309889689972630981989689947263098896899726309889689945273889872388895273889827388985147206888882706888984288288417206888882881270888882910543729899372989943729899372989954729887298847298872989054884885488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4186880.mids PN4.CrossLeaf.Archive.CrossStrict4186880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4186880.numeric) 210 46) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187136.mids PN4.CrossLeaf.Archive.CrossStrict4187136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187136.numeric) 0 91))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1795 134)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9296
namespace PN4.BankArchive.Chunk9297
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10107955; DFS class starts [4187227, 810889, 55938]; lengths [159, 128, 0]. -/
def input : Box := [(0,2048),(0,1280),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(1184,2368),(0,2368)]
private def inputKey : Nat := 33132357878204693186058138454211031839123633376009243261020082425504431357952
private noncomputable def shape : Shape := (BankGlue.unpackShape 573 0x372054617329096489929619899239937109899788961329709489972946198999239937109899788946173290958829564889892399375889788961329709658899729654888992399371899788954610273993997388398273998388207399878808896102739939974898273998388207399399788088946102753998588738882739987882073998788088961027399399738882788388207399880889054162730988978992638898162370989789388926388981462730988978996237098978938894623888962388895416207888882881620888828841620888828816208888829095416888168984168881887290154362989963298994638996389954884885416298881629888146298862988488295409188091880914888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187136.mids PN4.CrossLeaf.Archive.CrossStrict4187136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187136.numeric) 91 159)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00395.records PN4.Certificate.Domain.DomainBlock00395.all_ok 1929 119) (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 0 9))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9297
namespace PN4.BankArchive.Chunk9298
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10108528; DFS class starts [4187386, 811017, 55938]; lengths [61, 49, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,2560),(12288,14336),(-10240,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969683756381007457548956298132206595831596473555315867648
private noncomputable def shape : Shape := (BankGlue.unpackShape 219 0x236709154270968809809820967888098427609809860980980982670980980980989091457268889726888957209889726888997091546209889620988946278889628899993670912548848848890914889709148890918967145098098095889145880989714588588915889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187136.mids PN4.CrossLeaf.Archive.CrossStrict4187136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187136.numeric) 250 6) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187392.mids PN4.CrossLeaf.Archive.CrossStrict4187392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187392.numeric) 0 55))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 9 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9298
namespace PN4.BankArchive.Chunk9299
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10108747; DFS class starts [4187447, 811066, 55938]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763271326826924657987261507516897552077333454667776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 58 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9299
namespace PN4.BankArchive.Chunk9300
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10108748; DFS class starts [4187447, 811067, 55938]; lengths [356, 136, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,2048),(0,2560),(12288,16384),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763271326130026370533179534343906356057072291825664
private noncomputable def shape : Shape := (BankGlue.unpackShape 983 0x45127603594013276888788297882378893883218881298899359403818889903594601388838899935948993065947013888899965948999067359412038888895941298893594188959489734592889594893594895948936759489598748986759489594897489598276035941208888993594899035941889934899603594188993598903993997603591881598838803489188388063598838836886881267035401236788893688678882368893881328829823898012367887899368867888236889388132882982389840123678889368867888263893893881328829823898012367888936886882368893882318891388893540381888038298840381888038298890354701239988188970138298288188947102399882889701239988188993458850888970354601388828896012399882889460138883889601288889935488488903993996073541203888881203888884120388888120388888154298298429829845885883541881884188188154884885883745885884887458815888548880735428828842882884588518883548848854884883748887488588267031542078888206888842078888208884588588934588588903154884884889348897035418818841888934889039939967031248888148883880318883880731888388387889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187392.mids PN4.CrossLeaf.Archive.CrossStrict4187392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187392.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187648.mids PN4.CrossLeaf.Archive.CrossStrict4187648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187648.numeric) 0 155))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 59 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9300
namespace PN4.BankArchive.Chunk9301
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10109731; DFS class starts [4187803, 811203, 55938]; lengths [243, 49, 0]. -/
def input : Box := [(0,4096),(0,2560),(2048,4096),(0,2560),(12288,16384),(-12288,-8192),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753969680763271326130026370533182010261763858680579251781632
private noncomputable def shape : Shape := (BankGlue.unpackShape 583 0x0451267305914268889489591489859104894890883059148985914898591048988370591489845989095987591048988591098867301598818810888301888108883701888098710888823760980986109898671598987883688688126730154267888826788884267888826788882548848881548288488248881045885288845885880488488301548848858815488488810485884880883701548848848814588880915888710458858848808810948809867301488881088830881088830789788710888823670980987098867189878863883889451230674598959874898678886075985987880748987883067888806788868823068886788838812306714888188748886788860714888878807188878830688860880882607883883883889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187648.mids PN4.CrossLeaf.Archive.CrossStrict4187648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187648.numeric) 155 101) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187904.mids PN4.CrossLeaf.Archive.CrossStrict4187904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187904.numeric) 0 142))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 195 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9301
namespace PN4.BankArchive.Chunk9302
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10110314; DFS class starts [4188046, 811252, 55938]; lengths [64, 82, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(-12288,-8192),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607659137963016522283237991287573741468492892525555632083845120
private noncomputable def shape : Shape := (BankGlue.unpackShape 291 0x205417329609594899629590989973296598929688994173629094598996290948899732960989296889954713029659892968929608808826399399308868899417623993059880488820399399390889726039939903998638839899045172360989659896388992738898172630980989638899273889894517230689868838892738898127308868893878927388989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187904.mids PN4.CrossLeaf.Archive.CrossStrict4187904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187904.numeric) 142 64)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 244 82)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9302
namespace PN4.BankArchive.Chunk9303
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10110605; DFS class starts [4188110, 811334, 55938]; lengths [76, 96, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(-12288,-8192),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053408533992617646347694729158055687328879649662072219116781568
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x2740561372909459999729594999329709892974898961372909549848897290945888932970989297189895612703993990399399073489489398378978827039939903998078838896120739939939907359848839838788270399399039980788388999704516237098974899309878992637888968916237098970989309878992637888968994516230880883889263889816230880883889268989094516278989288162789892889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4187904.mids PN4.CrossLeaf.Archive.CrossStrict4187904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4187904.numeric) 206 50) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188160.mids PN4.CrossLeaf.Archive.CrossStrict4188160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188160.numeric) 0 26))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 326 96)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9303
namespace PN4.BankArchive.Chunk9304
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10110948; DFS class starts [4188186, 811430, 55938]; lengths [38, 60, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(2560,5120),(12288,16384),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221986298931593096382715200744517711891460706549760
private noncomputable def shape : Shape := (BankGlue.unpackShape 195 0x672945013296788788932989129367888929801329678878893298912963788938929892945013729899378991729892980137298993298917298929897294051362989932989163298993689951629892981629896899294095167899816789989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188160.mids PN4.CrossLeaf.Archive.CrossStrict4188160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188160.numeric) 26 38)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 422 60)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9304
namespace PN4.BankArchive.Chunk9305
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10111143; DFS class starts [4188224, 811490, 55938]; lengths [40, 74, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,5120),(12288,16384),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221986298931593096179891104708001728238923689246720
private noncomputable def shape : Shape := (BankGlue.unpackShape 227 0x32764095127630989309896309893997609886889127630989309896309893997609886889940951267399399968991267399896899964509172399899091276399897899996740951278889126888994095189189974095189189940958892967409518918994095889740958894095889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188160.mids PN4.CrossLeaf.Archive.CrossStrict4188160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188160.numeric) 64 40)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 482 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9305
namespace PN4.BankArchive.Chunk9306
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10111371; DFS class starts [4188264, 811564, 55938]; lengths [729, 207, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(8192,12288),(-16384,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357077235584247178084986877046353254079319987978055471104
private noncomputable def shape : Shape := (BankGlue.unpackShape 1871 0x51376205941370688868876088868873288688328868831072688828827888207888078881706298829862980882978859431088817887883201888810298829805941328826888238881320888207888823888459381885938188205946138878896301888178829895946388938629890459168985913888459388593886205947138838897310888168889594387893789718890594178981388845938859388290594818845985987629590412982981296882984129881298298295904188168884188188629590418817888418818829590481884887263059412768887882881237889388278884591388859138889305941689812689884591885928893640591885980591885984059859805985986459018885901888459088590883265904178981789841881889645908859088405988059886295940880882945985981362704513670288887088867298298729882637889389368868813620788808820888672982987298832678886882968851302675888789678882688862907888290788823067888688930688867888132067488878968806788886290748888290788823607888078989306888678885431688288162988298320188818812968829843168881629882983268881296882980457138688688917638889768895713068986298832982989173298629829897263998388945387891388688531887188931881688870541326888268882388813208882608888238884132882688823888132088826088882388845381883818853818838188054138881387898413888138288845188188538838872045613789788388963188178889563291881298298963298129829895463889368962989463889386298905413888138689288438188138884538885388829054188188481885488488672905412968829812938929841293892981293892985412982981298298413892981298298290451788817898517298881729888541881298841881298872905416888162988841638998162988298541881688846188961888290541881884188168985488488726305412678878838827888123078889388278884126788788388278881236889388278885413888138298288413888213898893054162889812689884168981268988541882884689288936045188851881884588588045885884588588640518885880518885880458858845885886230451789817898517288981278988541881388841881889304588588458858854088088048848832905488858829054888588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188160.mids PN4.CrossLeaf.Archive.CrossStrict4188160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188160.numeric) 104 152) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188416.mids PN4.CrossLeaf.Archive.CrossStrict4188416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188416.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188672.mids PN4.CrossLeaf.Archive.CrossStrict4188672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188672.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188928.mids PN4.CrossLeaf.Archive.CrossStrict4188928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188928.numeric) 0 65))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 556 207)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9306
namespace PN4.BankArchive.Chunk9307
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10113242; DFS class starts [4188993, 811771, 55938]; lengths [268, 127, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(0,5120),(12288,16384),(-16384,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357077235675592424214743217598029902106479717229145378816
private noncomputable def shape : Shape := (BankGlue.unpackShape 789 0x591326704532016759859878967887891678886881067888688068881290674898788678882906888320167488878967887891688688106788880688812906748887886882960888945320188882910888320188882916888904537102988298971290882989137298972968892739993889453298172989298329812982989074563291881290882989632918812982989997453862989386298999607451320688882068888238881230880688838823888945138288288138288288974538288382889453883889074521388882168988945138881388897458894588962970451293688929812963898298945129829812982989045129881298894512988129889297045162988816298889451688861888904516898168989451886899263704512307888938823898123068889388238989452138988213898890451273999881278988945138881288899370451263999828821689889452882889993670451881889458890458894588970458894890458894896740588588940588588974058858894058889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4188928.mids PN4.CrossLeaf.Archive.CrossStrict4188928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4188928.numeric) 65 191) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189184.mids PN4.CrossLeaf.Archive.CrossStrict4189184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189184.numeric) 0 77))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 763 127)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9307
namespace PN4.BankArchive.Chunk9308
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10114034; DFS class starts [4189261, 811898, 55938]; lengths [575, 176, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798385983942095776041722918912412928358351907828009025536
private noncomputable def shape : Shape := (BankGlue.unpackShape 1501 0x4517236094598598059418817988459188591886094598598405918859188059188591883069459859864884598598640980984059859805985986320459126988859126938888459128885912888045918859188459859824059188591880591388859188405985980598598230459127838878828859127388683887882788845917823888288591278088884590132888812788885901327888288812788883045917888591884591885984059188591880591885982736409809840980986409809840985983640959809840959809598640959809845909859098734609809868864884883640980984098098640988459859813726095488488045179881798851792888179288845885188188609488045885884886205413698698812693888841369888169238888541698812888418818804518885188845885882054127388388788288127388638838878827888417238882688828812738863883887882884512788881278888512780888812078888804517888188512888188451888588762095488488094882504188188481880418818848188045885884588862054188138884188138885418818848188045885884588588205413278886883881327888288841378888132788888541268888127888841688812688880451881885188188451888588327609488094886094588809458858876098488609840980986274588098458809874884887245880984882450980980958845888591327609458890541279888941279888945188188960451269388881692388889451881889045127308886388388786882788812738863883887868823888945120788888120788888970695489489648948960458188945889045188128889458897260945889045188188945188188960948904588948962405138881388851881889045889458892405132788828881327888288851278888127888890451881889458893267094890948970948909458897609809860980982674098940989740989409897684896489489)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189184.mids PN4.CrossLeaf.Archive.CrossStrict4189184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189184.numeric) 77 179) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189440.mids PN4.CrossLeaf.Archive.CrossStrict4189440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189440.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189696.mids PN4.CrossLeaf.Archive.CrossStrict4189696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189696.numeric) 0 140)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 890 176)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9308
namespace PN4.BankArchive.Chunk9309
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10115535; DFS class starts [4189836, 812074, 55938]; lengths [333, 60, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(0,5120),(8192,16384),(-16384,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798385983942095776041722918912412928358351907828277465088
private noncomputable def shape : Shape := (BankGlue.unpackShape 785 0x45173602459859848824888204598598488048886204598598488048882045985984598598048848836204598598459880459884882045917888591288845985980459859848862045985984598598045988488204591288859128884591885918840598598059887326048884088088648848862408884882408808848863240880884882408808848832405988088408882405985980884088817326048848804588588488068488688260548884880458858845885886048880488488632045885884880488820548848845885880488488320451388818851881884588588045888488204512888128885128881288845188188518818804588588458886273088488304888408887388348848872304888408808834884883240880884882405888088408885912730648945889684896048948904588948936045889489045188188945889604588948904512888128889458897306886886088048983604898048986048980458894892763088088308808863088088304898408897638838863883088489)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189696.mids PN4.CrossLeaf.Archive.CrossStrict4189696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189696.numeric) 140 116) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189952.mids PN4.CrossLeaf.Archive.CrossStrict4189952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189952.numeric) 0 217))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 1066 60)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9309
namespace PN4.BankArchive.Chunk9310
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10116321; DFS class starts [4190169, 812134, 55938]; lengths [694, 138, 0]. -/
def input : Box := [(0,8192),(0,5120),(4096,8192),(0,5120),(8192,12288),(-16384,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020512729082332962155152795932388551979127758971987836928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1663 0x0517263059418817988459188591884590188188590188188345909859098459098590983604598598459884098098645908859088459859862305941728826888288127688638887882884591278888591278388884590178288817888590123788888127888830459178885918845918859845901881885901888230594128881268988459188591288845901798818859016898188340598598059859845908859088723645909859845985986459859845985983648848864884882634095985909845909859098345909859845909859836409809845988645988459881723605418817988418812798884518885188188094588588604518818851881884518885188840958809588360458858848809488640588588058884098098263045127868878828812786887888512768863888788288127688638887882884512788881238888512783888812388884051782888178885127888812888051237888881237888885127888812788883045128881268988512689881268988451288818851288812888405179881288851288812888051268988128885128881288836045178881885128881884518885880458858845885886405188851888051881885884058858805885882736409809840980986409858845885883640958809588409809864509809850988409858873648848864884883640980984886458884588851732604598598488045985984886048884088826045985984598598405988059886408808840880883260459128885912888459859804598598459886405988059884088088620459178885912888459188591884059859805988240598598059859840598808872346088088688460885986088834688846886883264059880884088088460888688264059880884088088460888688137260458858848804588588488604888048882604513888188512888188458858804588588458886045885884880488488726045885884588588045885884588860488488408808826045128881288851288812888451881885188188045188188518818845885886045885884588804588588488327460880886886408808840880887468886488488274608808860880886405888088408808874688688640888488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4189952.mids PN4.CrossLeaf.Archive.CrossStrict4189952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4189952.numeric) 217 39) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4190208.mids PN4.CrossLeaf.Archive.CrossStrict4190208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4190208.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4190464.mids PN4.CrossLeaf.Archive.CrossStrict4190464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4190464.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4190720.mids PN4.CrossLeaf.Archive.CrossStrict4190720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4190720.numeric) 0 143))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 1126 138)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9310
namespace PN4.BankArchive.Chunk9311
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 10117984; DFS class starts [4190863, 812272, 55938]; lengths [216, 89, 0]. -/
def input : Box := [(0,8192),(0,5120),(4096,8192),(0,5120),(12288,16384),(-16384,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020512729173678208284909136484065200006287488223077744640
private noncomputable def shape : Shape := (BankGlue.unpackShape 609 0x059127630541792888941279888945188188940517988188518818893094588945098098963045127638886388388788278881276886388878827888945120788888120788888940512378888812378888851278888127888893045126798988126898894512888128889405168981288851881889763054894894890458894893094894098963045188128889458890451881889458893045889458894058858892376094894098960945889409897645889458896458894588973609848964898630984893489489591327604588948904894896045188188945889045889489670489804898708804898276045889458890458894896045128881288894588904588945889760489808860458894890489827360880886489489360489804898640889408897368868836088864898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4190720.mids PN4.CrossLeaf.Archive.CrossStrict4190720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4190720.numeric) 143 113) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4190976.mids PN4.CrossLeaf.Archive.CrossStrict4190976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4190976.numeric) 0 103))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00396.records PN4.Certificate.Domain.DomainBlock00396.all_ok 1264 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk9311
