import CrossFrames0055296
import CrossFrames0057344
import CrossFrames0059392
import CrossFrames0061440
import CrossFrames0063488
import DomainBlock00010
import DomainBlock00011
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData000
namespace PN4.BankArchive.Chunk160
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 157735; DFS class starts [56948, 21548, 370]; lengths [87, 41, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841943240791411540311628289787499720272739110063286156194238464
private noncomputable def shape : Shape := (BankGlue.unpackShape 255 0x029547391893910868808871399398391086288808688473983961881887391883961088818854297139991396028848795980288485983960848808488297139698396893916027948887498459828802885799288607848879498085982947391886391508885883915088887391688839615087848808850888150888588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056832.mids PN4.CrossLeaf.Archive.CrossStrict0056832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056832.numeric) 116 87)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1068 41)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk160
namespace PN4.BankArchive.Chunk161
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 157991; DFS class starts [57035, 21589, 370]; lengths [155, 18, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409073664791268736254704540279731008017662024166053793792
private noncomputable def shape : Shape := (BankGlue.unpackShape 345 0x529439167028824888024888425988259398598078872884828867084880288459825988078878488391670288245885885880258882543983908843908839088458858807828872588825868858867082488802882458818845885880788728828829439671085288808588102588852488488288085488488710888108548880858839671028852888085288810258885243983984882488802885248848828871085880881085288808588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0056832.mids PN4.CrossLeaf.Archive.CrossStrict0056832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0056832.numeric) 203 53) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057088.mids PN4.CrossLeaf.Archive.CrossStrict0057088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057088.numeric) 0 102))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1109 18)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk161
namespace PN4.BankArchive.Chunk162
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 158338; DFS class starts [57190, 21607, 370]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(-7680,-5120),(-8192,-4096),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235560434962384836120802015552435892655976888686592
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1127 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk162
namespace PN4.BankArchive.Chunk163
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 158340; DFS class starts [57190, 21608, 370]; lengths [166, 54, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235514763036218245404610626319271011435119600752640
private noncomputable def shape : Shape := (BankGlue.unpackShape 439 0x1639704259882597839859842597885978859278168839878608188088042596885982593960818818859038863888459248618818848608188088259617394808839480858839784808813978488397885960317888784818871483883881483288288384880387883178887188481883970428825988459288592688688042882659886598846259859828865923918838088592883967045982188598425985982591885978188045928859218818842591885918821593967888593985913688678883887048598459859288048628884628882615988865988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057088.mids PN4.CrossLeaf.Archive.CrossStrict0057088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057088.numeric) 102 154) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057344.mids PN4.CrossLeaf.Archive.CrossStrict0057344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057344.numeric) 0 12))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1128 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk163
namespace PN4.BankArchive.Chunk164
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 158779; DFS class starts [57356, 21662, 370]; lengths [876, 132, 2]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235560435659283123574886464643284591299745145706496
private noncomputable def shape : Shape := (BankGlue.unpackShape 2019 0x391670245783987839857839878391885478878847887808854279139688396887803883188618887283882139086883908830818808618884271881639839839688738803886381883887218838821396883968836188860818808802453901688816788868839601881788808188539016888167888688396078871881588808178885403883618886781888038688367888768861888403868836788867818878803868836788867818878852413967059845985978805948845929859290818807848874884598596883967082948805982945985980788782948839176048845978859808488605948859429083918829083980488429688298670829488059829594887082980829488403617887881886718812488848878188316725988459288259859878488678485987886712488488482881245985908688459859845928859288712888142882884868830167828886788817642888864259808825988288768864388880761881886125988288188761247888788478881288861259408388087885948845928859288124886884688824163970588548788784880548848854298290861888429829688397085880588548688688396708295880488294588588708808529883916705885478884880548848854290839688290839842968829788708588058856488864888760854888085886048829548848808529884603718812888718812588828873152888812578885885288831254884885488854888125480868848088548848854288288482883078817852888788078188715888152882885488867301881528828858801288815248882885488488301288815248848824884885488488012588825888152408a0868840880882408a088488542188828842882883078188715888152888588701881588588012888152688828854886887025488488548848852467988796994679997863889246788878688467888786880256439839886439839885648886483888562439108788088391087880884308188081883081880878188428823983896243917887883917887884308188087818830878870880818824839848398670421885882588588452178887813888217988781388857188218813888728821398813888041253983985388380885288288123958688538088380883298285882145396780829808788396780829878853967808298788396780829878845396883968839568868841530868806886784887883608886708808148880878853808688386788851308786880786887688614888838087881367888760888608588088387868870528828852148884879842887928805382886482888251648883986148398818856148388388488641388838188488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057344.mids PN4.CrossLeaf.Archive.CrossStrict0057344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057344.numeric) 12 244) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057600.mids PN4.CrossLeaf.Archive.CrossStrict0057600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057600.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0057856.mids PN4.CrossLeaf.Archive.CrossStrict0057856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0057856.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058112.mids PN4.CrossLeaf.Archive.CrossStrict0058112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058112.numeric) 0 120))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1182 132)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block0 PN4.Local.CapBoxData.ok0 370 2)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk164
namespace PN4.BankArchive.Chunk165
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 160798; DFS class starts [58232, 21794, 372]; lengths [441, 35, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-14336,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409076657946621989943881021426268410965286279516036028416
private noncomputable def shape : Shape := (BankGlue.unpackShape 951 0x294639715042882884288278688786880288482885048848288084881504288263978839860878884264888648882617588539883978839158886750838880388548388837887884028828802882658886588850428821881884281882163988816388838804828848218868839715028848288084885084880881504828842886239888048848288504884862888084886739150247887884882478618887816888748846388863888024888248878488504288288478288782880488488391502463978088397883967818878846780838808867388083883882467139588398139508488839508883971881588867139508883958813950848883950829883971881588846730858808518883018815288880518885128848818873858830858850818886730818808518883018815288858805188851248884881887380883085880851888024688678884688688246578188858867851888588467853888588678538887880542139883818821398838188428828852413967888398139678588839841368867808883868813786887688608883878824168881688846188838788397150288248848808288508488088150264888648886243978839788438838788248848802882648886885064888624884882880862888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058112.mids PN4.CrossLeaf.Archive.CrossStrict0058112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058112.numeric) 120 136) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058368.mids PN4.CrossLeaf.Archive.CrossStrict0058368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058368.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058624.mids PN4.CrossLeaf.Archive.CrossStrict0058624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058624.numeric) 0 49)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1314 35)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk165
namespace PN4.BankArchive.Chunk166
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 161749; DFS class starts [58673, 21829, 372]; lengths [87, 66, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209597805103265915333192992575022225591394774798540753220947968
private noncomputable def shape : Shape := (BankGlue.unpackShape 305 0x75029463979997963918994296793910888929796391098990294679896793989294679391889679391889054296391087880883982963910878808839929463917888863971881883985429639170848598048848659887088084883910888296391705985699688062899654892888708588086588839179979842963917588508887858839188296397150888588150868885088839188)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058624.mids PN4.CrossLeaf.Archive.CrossStrict0058624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058624.numeric) 49 87)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1349 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk166
namespace PN4.BankArchive.Chunk167
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 162054; DFS class starts [58760, 21895, 372]; lengths [224, 70, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429843220663647422027881122397382477107200
private noncomputable def shape : Shape := (BankGlue.unpackShape 587 0x39670452913979882917939882951783988781398852941783968839817939608883979829471881396883987189139688398029451396780880883968813967808878839688513967088081880878839678881396780858878839678882954139670488482880481288842882188159887084880848288396780887881396701488812488488288012398388288214398398814385883858838870812888018821398815888396708808288780884139670854888048588458852888708808588396780887881396705885288805148882885214888148882848870858805885288839678082887887054291882939829488529413988139798829439839798029543918839188439688396882954163978883983916780888688463917888398396178888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058624.mids PN4.CrossLeaf.Archive.CrossStrict0058624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058624.numeric) 136 120) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058880.mids PN4.CrossLeaf.Archive.CrossStrict0058880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058880.numeric) 0 104))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1415 70)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk167
namespace PN4.BankArchive.Chunk168
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 162642; DFS class starts [58984, 21965, 372]; lengths [822, 124, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346629675972977004199098675907561539698071457792
private noncomputable def shape : Shape := (BankGlue.unpackShape 1891 0x3976402957139881396088839688718839168885297391488839164087828808840828808864088840888297391883916548885886488829057813988781398857398391468888783916888294057939689796895796391088897963918895079398793968908796896405293916702884258882880248884253983985882588588708248880288428828867084880488428828870880848829396710854888084881025888542398828842888048845885887108588810854888084885293971640257887839858788725885885239188318808488239188318868802588788278588785880425885882884527887882788788528828864052882885782887828188028878588045888452882885881604253910878808839678188188530868808786883678886780880882539188396885387886788845239176408888640858298088408887648886408298808837108688088160845888088608887061888614888188601488814258888458880188148882397164088848864888614085298808840829881408880887361084888188601881488488084188863108458880848801488814528828884588830814888018841588885239417888873848834188846888239478688873848864381888388042568863988568868825885884526391888630818808788388263917888863788780888526886388826886388860412539839853883883858851288828842153978608883978648883958851378870886088838788137868876886088838788215398398398513888138788804538828858845218838688218863888528828829739615402887288218838808288408788088450878288088508881504884288808488508488088396154023967888678388788271639883986139548883958839188763188508883886310888508418884883188508880268868827864888768864888402688688278688786880288288405218838828852139788831788817868882188388502882188388082881504288842639886788828840828808850488462888808488029513976408888640828884088839768864088886173948839408883978488397188188529397146082880886884608888164028588528828808840288588864028858884088829739614588848814888396145082880888450888814508888458880429563917808808788391896397818839829539617888863918884529639170488459880429884598598708498048845898929639715088858815088850888397985296391748840888788391982963978188398)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0058880.mids PN4.CrossLeaf.Archive.CrossStrict0058880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0058880.numeric) 104 152) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059136.mids PN4.CrossLeaf.Archive.CrossStrict0059136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059136.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059392.mids PN4.CrossLeaf.Archive.CrossStrict0059392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059392.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059648.mids PN4.CrossLeaf.Archive.CrossStrict0059648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059648.numeric) 0 158))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1485 124)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk168
namespace PN4.BankArchive.Chunk169
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 164533; DFS class starts [59806, 22089, 372]; lengths [136, 60, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870346629675972977004199098675908282126633567014912
private noncomputable def shape : Shape := (BankGlue.unpackShape 391 0x3976402951783988781885297188139688829783918802951888529781882978802945398858845293979929398529398298640529139768860888397882913976886088839788295139760841888084886041388884218813858881288804884288839768860848881397640888088640588528880858808458883976886088805291397868839829139786883982951397488640888839788391786488878804529391882939188295398398452939167808898293961788885293916898293961889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059648.mids PN4.CrossLeaf.Archive.CrossStrict0059648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059648.numeric) 158 98) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059904.mids PN4.CrossLeaf.Archive.CrossStrict0059904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059904.numeric) 0 38))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1609 60)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk169
namespace PN4.BankArchive.Chunk170
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 164924; DFS class starts [59942, 22149, 372]; lengths [328, 158, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020518715119002337294491897278706211269672075180231380992
private noncomputable def shape : Shape := (BankGlue.unpackShape 971 0x42967139502947863988786398829476886395883987398639518883982904884788788395042978829788429783982978391880429829842982983915029467395188839510888839785886739188391508885088873983918842967395108888395148088480881883957188148887882967395108808818839510288248848804884881883975188851088880294678886783988294678539885886785398878850294391678886883917868868829461397858839788391788839617588508887881788804296788829678882946398863978883917529048846896798929084885029463988639882946395788886397888294088088750294882948829088502948688294639886398804298298429829829173965402978688297839688290798788429088290885294087980882948863954029673918839150888588739839188297639154888588391886395140888408881883951488880296718813988783982976188861398398398402967888296785398878802968829678883954029639882963978882906896398842908829088397645029829783980829850298298088502984298298294886450293917868882939176886548888786880297868829678398850291398829391788802982939854029829396880298298408298088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0059904.mids PN4.CrossLeaf.Archive.CrossStrict0059904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0059904.numeric) 38 218) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060160.mids PN4.CrossLeaf.Archive.CrossStrict0060160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060160.numeric) 0 110))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1669 158)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk170
namespace PN4.BankArchive.Chunk171
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 165896; DFS class starts [60270, 22307, 372]; lengths [0, 1, 0]. -/
def input : Box := [(0,8192),(0,5120),(0,4096),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357077235310210045845973016099596183032479519400926396416
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1827 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk171
namespace PN4.BankArchive.Chunk172
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 165898; DFS class starts [60270, 22308, 372]; lengths [314, 250, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357077235310210045845973016104548018747484766414577876992
private noncomputable def shape : Shape := (BankGlue.unpackShape 1127 0x54391670295439086883918843968839688295439610878808788108883961087880878810888439610878808818839610878808818805294398391884293968829396885294396718887893971688818842939618882939617888188702954884882954639883968846398863988095294689398294689689670952941396889139688942913968892913968890952941891398929413989139897095429829842982980954298298429829813967029543918813988461888618884295391608788088608788863910878808839188295391678886886139788398391880452939829391885291882918845293971888293967888529397188829397887029458858829453968863988539868809452939829398529829839670945291396889291396889529139892913989094529139892913989529189291897094529829829588094529829858843916704295396886398829563988688529463918839863918839188294639886398805429396882939688294639886398829546391883986391883984639886398870294588588529486894298298095294882948867092945391896885391893982909541398913989418939870929458858850929488294098098163970429561888688295688845296391883982961888529618882968840529639882968829563978986188805296882982956188883970294588842958829588409295880929839670942951398939829518984290951398918909295887094529882984509298290985098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060160.mids PN4.CrossLeaf.Archive.CrossStrict0060160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060160.numeric) 110 146) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060416.mids PN4.CrossLeaf.Archive.CrossStrict0060416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060416.numeric) 0 168))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00010.records PN4.Certificate.Domain.DomainBlock00010.all_ok 1828 220) (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 0 30))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk172
namespace PN4.BankArchive.Chunk173
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 167028; DFS class starts [60584, 22558, 372]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-7680),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376757198645759762464808489406967281791804544929792
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 30 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk173
namespace PN4.BankArchive.Chunk174
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 167033; DFS class starts [60584, 22559, 372]; lengths [157, 22, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918042225844219621580839189276925260762176047566848
private noncomputable def shape : Shape := (BankGlue.unpackShape 357 0x452939617024888425988259398598048842882598870488459859808485981708482880848870848808829639170288458852888048848588708485880848839170854888084887088829539610725888258887254390883908843983908854884885248848824884880728887521884882188854884881072888726588868825888078872885883961072588828875243983984882488852488828807588875248884885288810788752888588078875888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060416.mids PN4.CrossLeaf.Archive.CrossStrict0060416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060416.numeric) 168 88) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060672.mids PN4.CrossLeaf.Archive.CrossStrict0060672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060672.numeric) 0 69))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 31 22)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk174
namespace PN4.BankArchive.Chunk175
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 167391; DFS class starts [60741, 22581, 372]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355918042225844219621580836713396846690001626383538176
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 53 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk175
namespace PN4.BankArchive.Chunk176
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 167393; DFS class starts [60741, 22582, 372]; lengths [291, 65, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577355917996553918053030864645324163681808780769095604224
private noncomputable def shape : Shape := (BankGlue.unpackShape 711 0x561739402596885982594867888594867888025963910888398596083880882596173948085884839839748088813974888397885967031884884188138288388418810838838873081884808188483883940259882598598059278878859721688688648188828839704592885921881884592188188259139678883985916387883883884059859805928825978859788391704288265988659884265988659886259391885938788259859840828802598862598788298704598659884659886259859828840880598598613974502882648886488802882885026391883986388826173948848398397883918864718883108788875088818831884858802882651888865488884508288288502788788276188887648888028828839745028828808805218818828852163988816388838821886884508885028828808839715408288028862888480868854088086288848088145288850862888088458850888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060672.mids PN4.CrossLeaf.Archive.CrossStrict0060672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060672.numeric) 69 187) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060928.mids PN4.CrossLeaf.Archive.CrossStrict0060928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060928.numeric) 0 104))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 54 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk176
namespace PN4.BankArchive.Chunk177
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 168106; DFS class starts [61032, 22647, 372]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-6400),(-6144,-4096),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488811392767241394475466998332827671002453737756672
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 119 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk177
namespace PN4.BankArchive.Chunk178
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 168108; DFS class starts [61032, 22648, 372]; lengths [664, 142, 1]. -/
def input : Box := [(6144,8192),(0,1280),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488811392767248040716857970930450181869521206269952
private noncomputable def shape : Shape := (BankGlue.unpackShape 1613 0x67025439160878808860878883910688678886087888439610878808810888396108788087881088854038688361888671888788038688361888617888188406388863188188388038688631881788838852413967059488594290882908168880598594829870488459859688085948839670598295948808295987082948808298391670594885929408139883908805948859294887059859296488808592986705929829594880598295987082959808298460317288878871248884881488831745928859288459859875948859871459288592086888459288592881459859288485980317888718818831748848878871428825988485981488488306175988788188617594288288594887593885981764888878806712598859815988178878867159240868808388488594288081881592488859488712659886886598815985984216397045885884529829852908618882968804884298295883970488458856888084868839670488294588588082948870829488088630172888788174258882588588428828874858848801724888288748887142588588250868808858845288852882881428825888485883018817658884887880178878871458858848688148848823916704588588529408168880868829468880488294588588706885629886298808296886702982954884880298294887082958808298630172888788175428828824888458858875488848801725888288728881725408a08688408885488488245885885887542882884288288458858830188175688868878801788788175268882885887568886880527439188391884884708688873888247398873968884768887388852741639088398396881396088839688418818874610838838838088361888608188088468968827416390883983968816390883983968849188476108388388380886997631880818838088689702645398398539839848864588588488642539178878839178878853081880871888308188087188852391708887883081880871888239178878830818808188452398828852398388239980652788488288288652748398847897892748884789789458825899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0060928.mids PN4.CrossLeaf.Archive.CrossStrict0060928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0060928.numeric) 104 152) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0061184.mids PN4.CrossLeaf.Archive.CrossStrict0061184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0061184.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0061440.mids PN4.CrossLeaf.Archive.CrossStrict0061440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0061440.numeric) 0 256)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 120 142)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block0 PN4.Local.CapBoxData.ok0 372 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk178
namespace PN4.BankArchive.Chunk179
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 169721; DFS class starts [61696, 22790, 373]; lengths [207, 28, 0]. -/
def input : Box := [(6144,8192),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753381196488811392767248040716857970930450542162988954048512
private noncomputable def shape : Shape := (BankGlue.unpackShape 469 0x6705213946886883948841380888138088821439839688398413888138882154396708298088788396708298088708884396708298878839670829808878854396883968843968839688154360878886078874888087883608788860788715988598087884360878886087488808788360878886087158888087885438678883860878884386788838608880521748888488214888481882517439839887488817439839887488854713888871388884713888817388887062158885488838488216543983984884886539888641538885881538838838845885880528828825178881689854868864889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0061696.mids PN4.CrossLeaf.Archive.CrossStrict0061696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0061696.numeric) 0 207)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 262 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk179
namespace PN4.BankArchive.Chunk180
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 170190; DFS class starts [61903, 22818, 373]; lengths [340, 36, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685753577358911197579794807085516067699890643012900744488572928
private noncomputable def shape : Shape := (BankGlue.unpackShape 751 0x6391750246391088839188396108881884638081883886380818838842613957084880848878839750829885883915788857888631058857488880878801578887885174884887488817888310858808850188178880882613957084880829878839750829885088839157888578886310588572888808578880517888188517288874888178883081588805885178888024688688468868842651398885886538888265139888588653888850247398873988476888768882476139883986997613983981886884763188188388699763188188388688042882884276888768882768886887052143983984884138883818824884885214396788839678884398398413688678883868813688608578888386882416888168884618881688805214888488284885214788788488471888173889824884883917506248848828864239188388239188388248848806288864888506288864288288488086488875062888261488886488808628885068826896488808288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0061696.mids PN4.CrossLeaf.Archive.CrossStrict0061696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0061696.numeric) 207 49) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0061952.mids PN4.CrossLeaf.Archive.CrossStrict0061952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0061952.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062208.mids PN4.CrossLeaf.Archive.CrossStrict0062208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062208.numeric) 0 35)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 290 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk180
namespace PN4.BankArchive.Chunk181
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 170941; DFS class starts [62243, 22854, 373]; lengths [69, 68, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607658745638171293182952184538621398647545832859500186175557632
private noncomputable def shape : Shape := (BankGlue.unpackShape 273 0x052947396108488088188619897391608588088608883916998294763914888391886198867391085880889397188929457613947897085999394808813948789394886198976139485883948588391489861989571639057897299975288993905899396058872958990872999196997613950789799708488939528929839150888598613999189)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062208.mids PN4.CrossLeaf.Archive.CrossStrict0062208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062208.numeric) 35 69)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 326 68)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk181
namespace PN4.BankArchive.Chunk182
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 171214; DFS class starts [62312, 22922, 373]; lengths [67, 67, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053408141667772417247408922409103344507932589996016773208494080
private noncomputable def shape : Shape := (BankGlue.unpackShape 267 0x704295639178878839863917888852963910878808839829639108883985429639710488486890848814884883979929639170628886548848980868970862989096993971898429639715488858814888397882963917508885088875088858839789042956739999639895296399929639894295673919999673999929567399996739999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062208.mids PN4.CrossLeaf.Archive.CrossStrict0062208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062208.numeric) 104 67)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 394 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk182
namespace PN4.BankArchive.Chunk183
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 171481; DFS class starts [62379, 22989, 373]; lengths [243, 66, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376757198645773054947590434602213024112874977513472
private noncomputable def shape : Shape := (BankGlue.unpackShape 617 0x67029541396708488088788396788813960788718880878839678884139670888788396881396087588808788396788829451396704815988428821598815988048848288704884828808488396708288088788139674085880588528884850888748088488396708887885139670125885882882153983985881538488384885880218818821588815888701288821398813848880288281883967082880887088813967052882885214888148882818802882588588705885288808588396708288878829054139788398139768883984139788813976889398451739648888739881739688878851739608288897398817396288887398870295439618883918843968939688294561397883981986391788839851639708889396893961788882905418818848398457689968951799861889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062208.mids PN4.CrossLeaf.Archive.CrossStrict0062208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062208.numeric) 171 85) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062464.mids PN4.CrossLeaf.Archive.CrossStrict0062464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062464.numeric) 0 158))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 461 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk183
namespace PN4.BankArchive.Chunk184
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 172100; DFS class starts [62622, 23055, 373]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-10240,-7680),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376848543891889518805360166054993720945115255558144
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 527 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk184
namespace PN4.BankArchive.Chunk185
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 172102; DFS class starts [62622, 23056, 373]; lengths [857, 104, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(0,2368),(0,4736)]
private def inputKey : Nat := 37316251727599899846030604399892802135828859789192331617784383976088195321856
private noncomputable def shape : Shape := (BankGlue.unpackShape 1921 0x7405293916702488842539839858825888048845288288588078874288848867048845288858808458880788748882963910742888488745288852888458858807887458884883910788754888488087488829539167042539160878886883961088818853086880861888638081883882539188396885386886388842539167408529829808840829887408298840888674082988408887084880883961740829588088408298874082988408881740888488748885361078874588848808748881087880878860174888788714582888458881458884880178881748887886310488475888788084788801748884881475288858878847588878830188147888801881478884788825394168868818839461888688536418888461888688634188841888384880452739887388827398873888528828842573916886883987391688688398573618886188188388763188188388688257398873988573888738887042653988856888528828846253917888391788853188081883088081885239882885263988688628880452886882884265788788865788882588658886704251398813988513888381882588588421539670888788396748887885396883981536088860874888087883688608478880885386883868825139881398851386888138880452882882588588425718881788857138888713888825885788188704218868828842165888688651883885882188588042888425885882886391745026391883986380888261395478888394578888391588588631085488808805188854188848830818850848880288265188886538888502688688264188848864388880828840527398868828852761398839868876381883886882788688502882788768880828874052188388288521396788839813860888388218838850288218818808288405288852178881788828805885288839175042888462398388862888408808854086288808840888740588528880858845082880880858805293916740888408887488867408884887882961397408884883947888391478884882953916470258858825885880288258858870880884708588082887886470288285880828878847088088788639147508288850888788475088850888788391475885887884788840295739160848886088839168887396108808818839618892957391604588847258858992880488478986405882880828808488391997639140588528980858842890883914589848861399939929057391688839188739618883985739164088848864888391688873961408884881883961899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062464.mids PN4.CrossLeaf.Archive.CrossStrict0062464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062464.numeric) 158 98) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062720.mids PN4.CrossLeaf.Archive.CrossStrict0062720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062720.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0062976.mids PN4.CrossLeaf.Archive.CrossStrict0062976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0062976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063232.mids PN4.CrossLeaf.Archive.CrossStrict0063232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063232.numeric) 0 247))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 528 104)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk185
namespace PN4.BankArchive.Chunk186
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 174023; DFS class starts [63479, 23160, 373]; lengths [52, 59, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053408141667772508592655052165443896184580617155746024298401792
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x74052963910878808839189296391088839952963917048846998084887084689808488391992963917508885987588588391990529396188829639188852963917488878839199296391488839840295639789963989295673918999673919899290539789398576398996739899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063232.mids PN4.CrossLeaf.Archive.CrossStrict0063232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063232.numeric) 247 9) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063488.mids PN4.CrossLeaf.Archive.CrossStrict0063488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063488.numeric) 0 43))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 632 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk186
namespace PN4.BankArchive.Chunk187
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 174244; DFS class starts [63531, 23219, 373]; lengths [172, 62, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038543964758376848543891902811085318015213723479602653554561024
private noncomputable def shape : Shape := (BankGlue.unpackShape 467 0x39670429513967084880880878839678881396087880883968829513967888398139688398429513967041288818842158881385888281880428884281882887048842888084288839670828808878813967405882588588085884082880828870845888408883967088878829513964708888788396788813964788847888396884290513976888398139768893985173964088883987398917396488897398829051739888139885173968887881739888704295391883918852918829398429513967088883968839617888829539168883961888429051883985176899867999052982982951888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063488.mids PN4.CrossLeaf.Archive.CrossStrict0063488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063488.numeric) 43 172)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 691 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk187
namespace PN4.BankArchive.Chunk188
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 174711; DFS class starts [63703, 23281, 373]; lengths [395, 182, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-10240,-5120),(-8192,0),(-12288,-8192),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544357083221620916553224325978397622824642733277114542346240
private noncomputable def shape : Shape := (BankGlue.unpackShape 1153 0x4613975042963915708888758883915888296391508788850878883915088858842963957148088480881488488718818839571881887882963951702884288288084887028828820880881788788395170888788188402963988296539788858829063988653918885885294067391881883978976139839839861888067391883993978976139588395881398861398890294673988867188978942967888296718887893975290416397883983983916788868841639758883978839678881639750888588395788839678882940639886139888063918886391883985294013988716888801397898173968887880294168881688829478816888391754029639882963958880296398829639518888429088290885402982968929068967899029488429829875029468839829463988639882940880885294088086890294882948816397540296391570888850878883915888296391574088840888788574088840888788395178878818802961394883983982961394588839458883918842906188865188858829068861888452906739188399739897613958839588139886198929061888671889852906718893986713988188718892906886883975402963988296395888029689296398842908829088542906896789929088429088298396742950139678883981396754888548885788839678880396886391888529013988139688398290188688429501397898173968887880188168882950188139880818875429039863988290884290882984295086890882950888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063488.mids PN4.CrossLeaf.Archive.CrossStrict0063488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063488.numeric) 215 41) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0063744.mids PN4.CrossLeaf.Archive.CrossStrict0063744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0063744.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064000.mids PN4.CrossLeaf.Archive.CrossStrict0064000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064000.numeric) 0 98)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 753 182)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk188
namespace PN4.BankArchive.Chunk189
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 175872; DFS class starts [64098, 23463, 373]; lengths [368, 318, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(-8192,-4096),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125023703391409902039840805498262299573108416200704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1371 0x765290946979391887969391892909479693919979193990294539791692909809688397912969809688517939690929839790969817939290983979096885294793916298429829860894887913962982909839609808842979139658858839688297913965895298839685886045293969179094887098098296939179098097885293916979092986970980958829391697909298690978829456939174859845985987488485986939172984858878488569391758854884887589508808869139758850888397858802954391760929488029829488602982948802948829459859870965982959860945985980945982983917029698629588295488806295882958862954884882954398398488709629829809629588293958843917629098290886029829588029829548887096298298609298092983917029698629829588602985298298029588529488298709658852988096529885298298294539167459298290884592980295985929874592980295985929845902982980295939188592939188764598059859840598598059829864590880598295984590829805939829598139765482982985429829088482986542980298298482985429088029398293984298029883976485885480884886458850888540880829848088539176029588529488488029548848845297882987298295886029543983984885429688296884298296980295439178883917888439178883917888295439178688788391786887884391786887883917868878876058829588039294882945881886053948839188295488488039129588588291539488488395881397650298488298502948842982980298488650294884298298029848850294398398429397882939788029488429829839765082980885048848808865048829808488504398398294880488298)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064000.mids PN4.CrossLeaf.Archive.CrossStrict0064000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064000.numeric) 98 158) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064256.mids PN4.CrossLeaf.Archive.CrossStrict0064256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064256.numeric) 0 210))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 935 318)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk189
namespace PN4.BankArchive.Chunk190
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 177244; DFS class starts [64466, 23781, 373]; lengths [268, 246, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-8192,-4096),(-16384,-12288),(-4736,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132673516952818643264472345943712654821285000676078398522808877056
private noncomputable def shape : Shape := (BankGlue.unpackShape 1027 0x6294509796913829839909796913929990957969318812988796939109880254791369459298299694295990979299365949945980929969409299092987913692909794986929790954884983640980980929498697940995290980929847913695409809809869509497980948836598529886950948809879136954290982984098869509794829909489365488854888695409809840988457931692094890986209809809249986219094991909821459859940980991480980948879316925098809862882098862195881982154898548881588588579316920979499098609299092498961920979809812790958909820979498097987931269509886909809659958816925985896925098850988524791603499932989034299298459879298329848836290982908869029488298791630298298930297848829798079295882958836290892904988690297959829847961324988208848832982098813248848820488488480883487984088088796312088878288120880882088813278088780882078488788780883784298288728802588858824791603598938930529885880548885883608829588690588879160352988935889350298808805298858836058885298869052988588479631298588120988598135288850299808835885088879613588508883588588153288028983808835488850888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064256.mids PN4.CrossLeaf.Archive.CrossStrict0064256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064256.numeric) 210 46) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064512.mids PN4.CrossLeaf.Archive.CrossStrict0064512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064512.numeric) 0 222))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 1253 246)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk190
namespace PN4.BankArchive.Chunk191
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 178272; DFS class starts [64734, 24027, 373]; lengths [256, 276, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(-8192,-4096),(-16384,-12288),(-4736,-2368),(-2368,0)]
private def inputKey : Nat := 28948400185707456724186946919559687697834678196430963637128597857430426107904
private noncomputable def shape : Shape := (BankGlue.unpackShape 1063 0x2045693179459298592909875948845985909817942959699296959099794592985929098693179542982982909970949940985881795294969829488795429829099489569317954690929869092994290986909975099909295881792969450980990958879546929099092984690999693179529098290987509985092980981795296909929489795290994298298546913704859929904598598294887904598599298372959929485987904598298298691730295882989302956989295880296949829698372909829095897902958929589469170359893993054898298054898589372982908879054898298697103529989329893290889103598549849832959852988329508880529982984056931792409809809870928809482887219409809819098214098098409809814809809488693179209809872098809288721958819821548880958815880985697312498848598124984882499831428825988459859812490894808842882088869713288208858832982599831259858848588125088858854988506931792094890948870928909258997192095890981209694880948820946888094896973120888588120880880288831206848868848854869848810268488684882698688026958986858806931792509880987099095298872195991958821509885098815880986973152889598152882885088813528885208808828835288852988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064512.mids PN4.CrossLeaf.Archive.CrossStrict0064512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064512.numeric) 222 34) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0064768.mids PN4.CrossLeaf.Archive.CrossStrict0064768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0064768.numeric) 0 222))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00011.records PN4.Certificate.Domain.DomainBlock00011.all_ok 1499 276)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk191
