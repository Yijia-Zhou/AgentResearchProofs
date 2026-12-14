import CrossFrames3840000
import CrossFrames3842048
import CrossFrames3844096
import CrossFrames3846144
import CrossFrames3848192
import CrossFrames3850240
import DomainBlock00353
import DomainBlock00354
import DomainBlock00355
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData051
namespace PN4.BankArchive.Chunk8480
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9235068; DFS class starts [3840306, 724965, 52327]; lengths [233, 37, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192250942235427909665907862196939766022808058463589368875008
private noncomputable def shape : Shape := (BankGlue.unpackShape 539 0x25430162987298298296881688298106275384884889758882753488402888028884388388538488488754884885882678975888687882067588975438838848854888678978806788788688301672988729829862982981682982981062745889974898274538028883889458897458894896278982748987882067489974588948968788067887886884301678872988682981688298106275889788725488858825888628827888260789807588878806878883061788817882986188188106275889788725488882588862882788826078980758888068788854310288881026878882882088831026888808810268788828820688884310288881026888820888301288881026888820888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840256.mids PN4.CrossLeaf.Archive.CrossStrict3840256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840256.numeric) 50 206) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840512.mids PN4.CrossLeaf.Archive.CrossStrict3840512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840512.numeric) 0 27))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00353.records PN4.Certificate.Domain.DomainBlock00353.all_ok 2021 27) (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 0 10))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8480
namespace PN4.BankArchive.Chunk8481
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9235607; DFS class starts [3840539, 725002, 52327]; lengths [99, 120, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454097419224488678866773872779237499224291715657201599362646016
private noncomputable def shape : Shape := (BankGlue.unpackShape 437 0x02543170969298972909891769290954998972909698937109692986098092989716909294992969098943170969897290989176909298972969098937169098609809897169092986929895413709897209698098932789827098981370928897269099098923709897688938841370989720980989327898278983170989278981726909809892789824530176889298188107296989729892907898301789881076929892982908853071688298978971069298698290889307688987016982981889543188120888831881207898828843812888308810888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840512.mids PN4.CrossLeaf.Archive.CrossStrict3840512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840512.numeric) 27 99)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 10 120)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8481
namespace PN4.BankArchive.Chunk8482
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9236044; DFS class starts [3840638, 725122, 52327]; lengths [56, 56, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420527281321527091948237989908987158385263050044352061521920
private noncomputable def shape : Shape := (BankGlue.unpackShape 223 0x2670945138692989138698951386929891693889970954132982609809809891329826098098098943129891260980986889132982680986889095413298298913298298943189129893129891298960975488488548848870954128891238889412889123888909541891894189189)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840512.mids PN4.CrossLeaf.Archive.CrossStrict3840512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840512.numeric) 126 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 130 56)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8482
namespace PN4.BankArchive.Chunk8483
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9236267; DFS class starts [3840694, 725178, 52327]; lengths [506, 185, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(12288,16384),(-4096,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919606166299466003356079507406616305647991519863130570752
private noncomputable def shape : Shape := (BankGlue.unpackShape 1381 0x3617029543969839691884396983969829548848398092954884887092954884882909584881702945391708887688839768818853910788868788397688688295439088390884397883908802945391883978953978939789295488483987092954398398439688396882909548848816702453691098098691097892983691886917898536917890986917098929836918869178984513698690986938869318818856913098288388693188188245369869188693818853690886910888369869188546938869388469388693880929549388493887024531670488809870488802988670980987098098167028828809870258858825888028828867209882987248882488831678870888678878816708887088088678872888531670298809870298802988670988709809816702882880987025888288028828862709897887209882098831678870888678878816708887088088678872888451307688698788076882882688837688288268788688317688878817688088788513076888788260887886808832688688268881376888678878836886882453061881886881607888072888862882788836088718886188178878853061887886881067887886886088278883608870888610888178878845301888102888288307888108885301888102888288307888018880254317698976889176929897298937169868897169098698943718891769897893718897169889453178981709892883789178985317897891728897893718891789824530188817088929837891885370889701888937897188945381883885382883886270954693886913889469388691899097548189469869854884838872094531688912688893168891688951368862882889136886889095413889123888941388912889209453189189381895318912989318918909541891894388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840512.mids PN4.CrossLeaf.Archive.CrossStrict3840512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840512.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3840768.mids PN4.CrossLeaf.Archive.CrossStrict3840768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3840768.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841024.mids PN4.CrossLeaf.Archive.CrossStrict3841024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841024.numeric) 0 176)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 186 185)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8483
namespace PN4.BankArchive.Chunk8484
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9237648; DFS class starts [3841200, 725363, 52327]; lengths [664, 68, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179988758102181151636949595153770350968641108856832
private noncomputable def shape : Shape := (BankGlue.unpackShape 1463 0x54316072948829498729829870295882982904888629708848829705888058881627054386983869188483884588588970548848848804958949827045381088838188530881026888820888382188854838848388054381883812988438838188458858870548388488485880548848848826705483884884588588970453828838853821888382885488488045885388845885886704884880498488705488488488058848831607294882948829788072954884882958829758886290758858878829705888058881620745386918838698538691883869897458858890745885884588588748848820745301888201688688188188308820168888188530298802618818818826888306888206818880188845382983829853829838298754382883828843883884538885388807543818838288438838288543883884838875488488458858826704538838853883885488488970543821888318812688884382188832982188854388388438838805438188381884388381885488488670548848858805848858870548848858805488488588431629705888098729058488588295088088629758858872950880882958088162704588588485889704885889274058858805382883885880458853888458858870458858858804858858862704858858897058858809588270458853883885488488458805885887504888048885088088361729058488588290588588295708808870880881729054884885848829058488588729504888048882950880488861270543883869846986938854884889075488488548848875885882705469869846986985488488970548848858805488488588127054368826888308826880884368868836882688854388388438838805438838298438838854884887054388388438838854884880548848858488270543821888368812888436886883688188543883884388388054388388438838854884887054884288288548848805488488588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841024.mids PN4.CrossLeaf.Archive.CrossStrict3841024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841024.numeric) 176 80) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841280.mids PN4.CrossLeaf.Archive.CrossStrict3841280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841280.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841536.mids PN4.CrossLeaf.Archive.CrossStrict3841536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841536.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841792.mids PN4.CrossLeaf.Archive.CrossStrict3841792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841792.numeric) 0 72))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 371 68)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8484
namespace PN4.BankArchive.Chunk8485
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9239112; DFS class starts [3841864, 725431, 52327]; lengths [740, 74, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179988758102181151636954546989485356215654760333312
private noncomputable def shape : Shape := (BankGlue.unpackShape 1627 0x5413706254188138884884588588254138881380888418813888458858864288288245885884880692548188488458858864298288248848807625418810988481098845885882451382888138885130288820788882881308802888845885188188692451388885138881388845885886725488488488254989498725481884818848588254884884883760928809258880962882887609248882095880982609498095886098098130762451388818851388818845885882541380883881380288838841380883881380883885418818841881886925418813888438838188548848876245885884882548848858862488488254884885880672451098816938885169388816938884518818851881889725410237886883883882388812306888068880388823888413028880268888238881302888206888823888541088810888410888108882541382888130982789828841382888138278983885418818841881886274588588458858874858848827541388813888418813888541881884838875488488548848837609258880925888260980958809688260975885887095488488095887609809588609809841376024588588548848825884880245885188788548848825488488588609298024858858825885886074258858825188188588972485885889704258858825138881388851881882458858858488042588588251883885882485885883760958288095288248886092882509809858098609725888298709528824888092588588137602543883884388693885488488254884884880254138088388318810888473818838837887188854188188470888718882548848388548848860925884880254388388483885488488254884885886072541698816938884691886918854188188418869897254884869854884882548848848870254130880288838813088088238884137888388137880883885410888108884138881088825418813888403888038885488488024513888388531881883885418818843883882548388488548848836709528824888092588870952488824884882095848809588609275848858488578878872095488488095848820954884885098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3841792.mids PN4.CrossLeaf.Archive.CrossStrict3841792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3841792.numeric) 72 184) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842048.mids PN4.CrossLeaf.Archive.CrossStrict3842048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842048.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842304.mids PN4.CrossLeaf.Archive.CrossStrict3842304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842304.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842560.mids PN4.CrossLeaf.Archive.CrossStrict3842560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842560.numeric) 0 44))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 439 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8485
namespace PN4.BankArchive.Chunk8486
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9240739; DFS class starts [3842604, 725505, 52327]; lengths [292, 2, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179988758102181151636954546989485356215655028772864
private noncomputable def shape : Shape := (BankGlue.unpackShape 587 0x54137064882488864884880648828846886886702488828802498488248882704884880488488074884887883764882088864882488862708808878827048880887088831076288258886288288627888728886207888788270880887881260748848878807548848854888748848806788748848867887882670880880758858878860788807888413670288288208808870258858828820880886072882982788788720588808820588808836752882882588875288208882588588627088088708887258088088258808836170258882882058880882578870888708887102584885882588852088820888120588808825808858816207588488788078882075488488588758858807588588788627058880588807887882075848858858788075888588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842560.mids PN4.CrossLeaf.Archive.CrossStrict3842560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842560.numeric) 44 212) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842816.mids PN4.CrossLeaf.Archive.CrossStrict3842816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842816.numeric) 0 80))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 513 2)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8486
namespace PN4.BankArchive.Chunk8487
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9241332; DFS class starts [3842896, 725507, 52327]; lengths [47, 36, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-5120,-2560),(8192,12288),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066667327740541552395061242467654970957962365911040
private noncomputable def shape : Shape := (BankGlue.unpackShape 165 0x670294513906788883978813908839853910762988298298298139076888839788294588539839802945139881885139709893981398829458858807294539188398539160989839618899729485882949589)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842816.mids PN4.CrossLeaf.Archive.CrossStrict3842816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842816.numeric) 80 47)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 515 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8487
namespace PN4.BankArchive.Chunk8488
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9241497; DFS class starts [3842943, 725543, 52327]; lengths [776, 220, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(8192,12288),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066667327740554844877843187662900713268037682216960
private noncomputable def shape : Shape := (BankGlue.unpackShape 1991 0x67204531647088807529882987880487298978876482980986298298146750888588758886752088088288250888588705288828829872468865098858864888264858896881348768868847887658886883748688874868848851306729453988539102988839829458853988729485398896729485882948872948829867245041388813088568883828838480188804818880513045688865729888758896748884885476288868876208808820888620888298478867288878832909827548609884884868976488868813548088854868883529885288853016882988016258882882788812882883810888045124838888851230788876488868838788238788812388884518885381288838824507148889388088057130984865889329829897138889530887108889388045188851723888981884851888720456381889856310982981574889488298961388894588538601888938804518885162388896891884853888290948588329709688609809827645091890980951382889189094588518986450988095189897609485880948860948809813760485298829804829829860482982980986745208888250188880588842588825088808872458850888048882948837629098298296887624850988488248588826485889648884530167888688688160482788828807888267880886883168881648882688853016298298296881688298106274588538088848588748588488274858897886274888788278982067485884887488967888067888688301678882981881607248882882880278988267088878968804513670288828807898276480880886886788823788768883881378876888738885130267485884887488967888267888688267045885128888485880485884887048588488098670488808807898237098098760980986883098788130762888288268886270488808878827088882376888768883884531881268888381885310288881206788880882088831881206888828820451376480989976482989973298298913789748893878951376092989976290948899732968829648899137609899764829899372989729894531688817689972989318818853107688982981762989929789310888162989298045137897288978913888513720988972609896899273889388137288972689893878945138881885318812789883818872045361098788961409870989729899361889164889689563109729892978817092989297098996130982978937298829894536896108889386895360188896102988298936088961088298904513689628893881638898516309820988962388891638288962889453888538168983889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3842816.mids PN4.CrossLeaf.Archive.CrossStrict3842816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3842816.numeric) 127 129) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843072.mids PN4.CrossLeaf.Archive.CrossStrict3843072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843072.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843328.mids PN4.CrossLeaf.Archive.CrossStrict3843328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843328.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843584.mids PN4.CrossLeaf.Archive.CrossStrict3843584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843584.numeric) 0 135))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 551 220)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8488
namespace PN4.BankArchive.Chunk8489
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9243488; DFS class starts [3843719, 725763, 52327]; lengths [55, 44, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-5120,0),(8192,12288),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066667327740554844675019091626384729615500664913920
private noncomputable def shape : Shape := (BankGlue.unpackShape 197 0x37629095488488290958829609588095887260945312989127888938128895312989127098689788931298912768888909453818938853189162989938618996094588518918909458858826409513889189095138298913889960945885880949589)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843584.mids PN4.CrossLeaf.Archive.CrossStrict3843584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843584.numeric) 135 55)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 771 44)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8489
namespace PN4.BankArchive.Chunk8490
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9243685; DFS class starts [3843774, 725807, 52327]; lengths [219, 59, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(8192,12288),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911439701795672934476262645583286375330484246822912
private noncomputable def shape : Shape := (BankGlue.unpackShape 555 0x137604295188829513978878871888294588539839802945885689689295488488629045885398848588967420513848838818853818880513888188588205137648886886748288488487883768868867488878813487884868837886885316887881678828867888318816888051376888678887688388163888688538188388240513888851888051374889748689937897891387893885318816898381884051888588051387893881388853888720451388885163098298963889163889689453888538618896388904588516388986894588588937629095488488290958488629095848897624095388809531891288913889409588095189189240958809568980948588624095880951891894098095889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843584.mids PN4.CrossLeaf.Archive.CrossStrict3843584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843584.numeric) 190 66) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843840.mids PN4.CrossLeaf.Archive.CrossStrict3843840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843840.numeric) 0 153))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 815 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8490
namespace PN4.BankArchive.Chunk8491
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9244242; DFS class starts [3843993, 725866, 52327]; lengths [70, 56, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,-2560),(12288,16384),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066758672986671308735612919115682851263153835098112
private noncomputable def shape : Shape := (BankGlue.unpackShape 251 0x10672954391029788298098391029688298290984391076882987880983910678829829809829453910982983910988539109829839109887294539160989689639188953916098968963918899672954390883901888439088390882954839848829754884885488488729609548848809548848829609548848809588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843840.mids PN4.CrossLeaf.Archive.CrossStrict3843840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843840.numeric) 153 70)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 874 56)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8491
namespace PN4.BankArchive.Chunk8492
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9244500; DFS class starts [3844063, 725922, 52327]; lengths [567, 213, 14]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(12288,14336),(-8192,-6144),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754165846178767194485094708715972038379036677020971790516224
private noncomputable def shape : Shape := (BankGlue.unpackShape 1587 0x3106729543910298829839102988298439188391882954391883918848872954396893968948896729539488488295882975885882909764888688167025413067529483982985294882987529488298967295882987298298675204aa43808838a041881a84808820485884880488852047897a948388048188488204888088752046896a948689048689488204888088290983290976888267509481890985094880987509488098967509880987509885883106752939488298529829875298298967298298729829809296881670524aa41a812a882458858848825438a380a8488540888805247a97388941881882488825438888588270546a963889689546898890756488989758882675091488909850980987509809896709809870980984135067888688088567208882887288867888352909829852678886882883105678886886788860982981567028880882789088678878825678886886588854123067588878968860754888588788075889788306888067888688230986788788388123067588878968860751888588788078983068886088823098609883884123088568883882388812308865888388238882543016298298298298012675488858875889678878826758887896881267888826888301678882982980162753888878827898267588878968812688826888430188801568882881883018880165888288188543018881026888828830188810268888843818838188205471309689629098932982968997310968929816092989296899471385689838897310988156898298954307188987012988188930789870129881889438708893870889054172386893889273889817238689388927388984172889817388985438188381884838827054613092982909832982978996130982909832982989461385298838896138529883889543608896012988893608896012988894386896388990754162380988962889612388828894618896188997543868863888488548848826709541309820988913098209889413889138890954138891388948189709541689916899488967095148894880948870958809588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3843840.mids PN4.CrossLeaf.Archive.CrossStrict3843840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3843840.numeric) 223 33) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844096.mids PN4.CrossLeaf.Archive.CrossStrict3844096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844096.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844352.mids PN4.CrossLeaf.Archive.CrossStrict3844352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844352.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844608.mids PN4.CrossLeaf.Archive.CrossStrict3844608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844608.numeric) 0 22))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 930 213)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block51 PN4.Local.CapBoxData.ok51 103 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8492
namespace PN4.BankArchive.Chunk8493
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9246087; DFS class starts [3844630, 726135, 52341]; lengths [213, 122, 1]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(14336,16384),(-8192,-6144),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754165846178812867108159586886247876703050256885597335470080
private noncomputable def shape : Shape := (BankGlue.unpackShape 671 0x310672945391029888391889294539188897294539889967294588929489297489829096788788167024531067452988945298897298967298298298290968816702453188a8945188892453888948902458894892489807245889489927489978826740989450988970989670980980983106788868860980981675088850888507898826788868894512306788868860748987880789830886088823098609883881230886883882388892453016788829880162748987882789826788868816288828830188801688288188945308812088883818890245731098098160989298973188158889945172388892789817898924530887018889387899453818889207456130982909832982989631881298899974563801888963889990745612388889618899974568889458892670945138209889138899094513889897094518989967094189909489709489098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844608.mids PN4.CrossLeaf.Archive.CrossStrict3844608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844608.numeric) 22 213)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1143 122)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block51 PN4.Local.CapBoxData.ok51 117 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8493
namespace PN4.BankArchive.Chunk8494
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9246758; DFS class starts [3844843, 726257, 52342]; lengths [165, 55, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(-2560,0),(12288,16384),(-6144,-4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754362008601199053438820344332787680508509883728325387501568
private noncomputable def shape : Shape := (BankGlue.unpackShape 439 0x4310672954888295488872958896729588298729829867092982909829709881672054138588388315888156888588488543883808848805418812888488548882054789738894885488805488854888720546896188948854888054888588290958862750948809809548887095880982709588970980983106729548882958872958896729829872982986729098092982909816702543188158883818848854128888488254388848854888025478984885488825488858827054689848854888907548889758886270954888095887098098270958897098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844608.mids PN4.CrossLeaf.Archive.CrossStrict3844608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844608.numeric) 235 21) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844864.mids PN4.CrossLeaf.Archive.CrossStrict3844864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844864.numeric) 0 144))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1265 55)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8494
namespace PN4.BankArchive.Chunk8495
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9247197; DFS class starts [3845008, 726312, 52342]; lengths [186, 37, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(-2560,0),(12288,16384),(-8192,-4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754362005608043700185131167851643619023419762096482499444736
private noncomputable def shape : Shape := (BankGlue.unpackShape 445 0x5413026754188188488548887548889674888789267887886882607541203888881208888418818854188188488754884885880754884889758880671588848878967888230978867098098709883098688123067458894897489967887886074512088881889451888974588948907458899748983067888688607489878807898230968867098098098309860988413067258882882789826788886270548885880588807888207588978808823678809867098878830986881306275888788278986288862075488858878807888207897880882630987883809863888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3844864.mids PN4.CrossLeaf.Archive.CrossStrict3844864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3844864.numeric) 144 112) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845120.mids PN4.CrossLeaf.Archive.CrossStrict3845120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845120.numeric) 0 74))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1320 37)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8495
namespace PN4.BankArchive.Chunk8496
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9247642; DFS class starts [3845194, 726349, 52342]; lengths [225, 38, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754362005608043700185131167851643618985640830233525471954944
private noncomputable def shape : Shape := (BankGlue.unpackShape 525 0x254301672982982982968829188106275348840288802888438838854388388488754884885882754884889758882675888789678882067543883884885488875488896788789067887886883016729829829829688291880162745380288838894588974588948927458899748982674588948974899678878821674898789678878916788868843016729882982986188810672548885882588827588978862788828826075888788078980678888306178829812988629880167254888828827897886275888827898621788818821888543102688882881206788880882068888301288828812067888808820688884301288881026888820888301288881026888820888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845120.mids PN4.CrossLeaf.Archive.CrossStrict3845120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845120.numeric) 74 182) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845376.mids PN4.CrossLeaf.Archive.CrossStrict3845376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845376.numeric) 0 43))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1357 38)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8496
namespace PN4.BankArchive.Chunk8497
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9248167; DFS class starts [3845419, 726387, 52342]; lengths [103, 118, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(0,2368),(2368,4736)]
private def inputKey : Nat := 37316315568753607659530287861294657293096084892203077254548428971535465725952
private noncomputable def shape : Shape := (BankGlue.unpackShape 441 0x205413709296899762909548889973290982960989913709296899762909999732909829609899413709689976290989937296889762909899317096899760982989176092989976298995430172989789188107296899298297088930712988978917029689298929708894301789298188107298929829789307188981076899789297890451372098098972609890989237897688938813720988972609896899327898278985137092889726098909892378976889388137098972609896899238789388543188120888831881208882884318812888308812888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845376.mids PN4.CrossLeaf.Archive.CrossStrict3845376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845376.numeric) 43 103)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1395 118)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8497
namespace PN4.BankArchive.Chunk8498
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9248608; DFS class starts [3845522, 726505, 52342]; lengths [88, 79, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(2368,4736),(0,4736)]
private def inputKey : Nat := 37316251728574053408926317462418721749833955374148937641305565488122498662400
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x270546130929789290975889329098297098996130929829097893290982970989946130929829097893290982978996130929829098329829789954360188896012982982989360188896012982982989436018889610298829893601888960129882989970541630982098098962388891623098098388962388894613288209882388896123809838828895430886188963818894638896388909453818838853818863889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845376.mids PN4.CrossLeaf.Archive.CrossStrict3845376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845376.numeric) 146 88)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1513 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8498
namespace PN4.BankArchive.Chunk8499
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9248941; DFS class starts [3845610, 726584, 52342]; lengths [59, 57, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(-2560,0),(12288,16384),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066758672986684601218394864310928593584224267681792
private noncomputable def shape : Shape := (BankGlue.unpackShape 231 0x267095431298912097880989132982096880989431298912678878968891329826098098688909541329829891329829894138298931891298970945316899162989963818995136896298996138899967095412388891238889412388891238889095418918941891897095488488095488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845376.mids PN4.CrossLeaf.Archive.CrossStrict3845376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845376.numeric) 234 22) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845632.mids PN4.CrossLeaf.Archive.CrossStrict3845632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845632.numeric) 0 37))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1592 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8499
namespace PN4.BankArchive.Chunk8500
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9249172; DFS class starts [3845669, 726641, 52342]; lengths [478, 178, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(-5120,0),(12288,16384),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911531047041802690816814322231313535059735336730624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1311 0x316702945391078887883976881885391068886883967881882954390883908843908839088029453918839789539188397892954884880729546398963989463989639899729548848829548848876092954398398439839829095488488629095488488290954884881672045136702988029880729897886720588588058882088088720880882983672982987298867248882488827098978813760888688672882887288836788788672888788531670298802988072989788670980987298816702588828802882887208808829867209882098827098978831670888788678878816728828872882986728887884530618818868861072888288278881028882883670888088617887881885306788188688610788827888012888288367088808861088788018880451367088808862708887882788863788278882388816378878838867388828851630788827880883088208886238882388816378828838288638828845301888168828863828838853068886188288638288288204513709897629899376889762989913789768993789789531709897688917609899768993178978917689978945318817088968931881789853078981078987689937897689904513789768993828813878938851378976899382883188178984538188388538288388270456130982909832982989613829838895613098290983298298961382983889456381889638188956380188896380889970456123888896188956123888896128889546896894689689094956898672094531298912688891368868895136886288891368868890954128891288941688916889209451382989138895318917899138890954189189418918972094563889618995618996189909548848829095488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845632.mids PN4.CrossLeaf.Archive.CrossStrict3845632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845632.numeric) 37 219) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3845888.mids PN4.CrossLeaf.Archive.CrossStrict3845888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3845888.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846144.mids PN4.CrossLeaf.Archive.CrossStrict3846144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846144.numeric) 0 3)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1649 178)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8500
namespace PN4.BankArchive.Chunk8501
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9250483; DFS class starts [3846147, 726819, 52342]; lengths [651, 66, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(-5120,0),(8192,16384),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726925220339140627762946357301079435894508513315016704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1433 0x54316702958829829058882907887886297058880882970880881627045386188838688530882061888818838261888188458853883880453818838853812988381884588588704538885388388485880548848848827045388853868938854884889705488488488049589498627045382883885382188838288548848804588538838854884887054884884880588588270458853888485889705884880498831607295488488295882975888029758858829788296705888058880758887881620754302988026188188188288302988026188818828843088206188880188830880268882885438298382984382983829875438838843883885438838848807543828838288438838288543883884838875488488548848820745386088938689538689386899745885889074588588548848874884882670543821888329821088884382188832982188854388388483880543818838298438188382985488488705438838298438838854884889670548848858805488488588075488488588758858843617290584885882950880887295088048882958088129705888580987295808829588617204538885382688838854838848388045885885882045885388845885880485885887204588538838854884880548848858824058880588588048588588127045885885488488970588588972045885885880588588290983617029548848829584882905848858872950488804884882950880488810297584885882975885882970588588058858861270543688628883088628884368868836886288854388388438838805438298382984388388548848870543883884388688548848805488488584882705438288382884368868836886885438838843883880453883885388388548848870548848854884880548848858821075438868946896899745885889705488488548848891075488488548848874884887054884885880588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846144.mids PN4.CrossLeaf.Archive.CrossStrict3846144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846144.numeric) 3 253) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846400.mids PN4.CrossLeaf.Archive.CrossStrict3846400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846400.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846656.mids PN4.CrossLeaf.Archive.CrossStrict3846656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846656.numeric) 0 142)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1827 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8501
namespace PN4.BankArchive.Chunk8502
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9251917; DFS class starts [3846798, 726885, 52342]; lengths [677, 95, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726925220339140627762946362252915150899755526966493184
private noncomputable def shape : Shape := (BankGlue.unpackShape 1543 0x5413670245138881885138088810388885488488254884884880245885188854888248848870245885885882588809288670245136886888138885130268888260888823888130886882884518885188188245188851388818845885880245188851388813888458858824588588488702451888516388981884588588254884884880925498949837620958809820980986209809820980987620958809820958809862095880982098098130672541038288838810382888098410388838810388809854188188418818825418813888418818854884882754188188418868997548848896725488488588254888588275885887588862075412306888068880388823888120638883880688826888413068882608888238881263880886882688854138288812387898841382888138288288754138881388841388810888541881884838807541088812888416888168885418818841881887548848854884882074516288981689851628898168989745885885488488074588588974884883276095880958860958809867098098709809826709548848809588709588095886709588098709809841376024588518878854884882548848858802458858858825885886024858858825885882909867024588516388886188845885188688245885885848802458851888458858824858858870245885885882488588937609528824888209588098625098098580982098588670925848858820958850980987209588098290981637025410788878810388809847688876883885418818847886882548848854884880245388853883885488488254884885887024516388868861788818851602888868861088818854168881688846886882543881884688688548848802451388838188513888188541881884882548848854888307254884885488488972584885882588820754689689486899754884885880754884889748858863720954884885098094882095848850980982709548848809548848875098094885098098372095880958820958809827095848809588709588098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846656.mids PN4.CrossLeaf.Archive.CrossStrict3846656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846656.numeric) 142 114) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3846912.mids PN4.CrossLeaf.Archive.CrossStrict3846912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3846912.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847168.mids PN4.CrossLeaf.Archive.CrossStrict3847168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847168.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847424.mids PN4.CrossLeaf.Archive.CrossStrict3847424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847424.numeric) 0 51))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1893 95)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8502
namespace PN4.BankArchive.Chunk8503
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9253460; DFS class starts [3847475, 726980, 52342]; lengths [280, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(-5120,0),(8192,16384),(-8192,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141726925220339140627762946362252915150899755527234932736
private noncomputable def shape : Shape := (BankGlue.unpackShape 561 0x543167024888288208808820788808867208882882788788162704858848804888074888788207488878807887886270588808870888270880887883160725888288278880278882882670880880788867880881620754884885488874884880748848878820748848878807888267058880588807887886078880884361702588588288258808875288208882588588127088088708887258858825888617205885880588820588808872508808808825880881270588809807888720880882088836710258488588258882508808858088210588858088108858812075888788078882075888788078886120754884885887588588075885887882075848858875888075888788210758858878807588878810788807888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847424.mids PN4.CrossLeaf.Archive.CrossStrict3847424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847424.numeric) 51 205) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847680.mids PN4.CrossLeaf.Archive.CrossStrict3847680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847680.numeric) 0 75))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1988 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8503
namespace PN4.BankArchive.Chunk8504
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9254022; DFS class starts [3847755, 726981, 52342]; lengths [107, 155, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,8192),(-10240,-5120),(8192,16384),(-8192,0),(-4736,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266593191357840590916789489331599323774230636196337094967676649472
private noncomputable def shape : Shape := (BankGlue.unpackShape 523 0x6750942913965848857887889291639098395878890942961395748887488488951397098488939170948842980989296153909839709809895139709809891397098098952909413976858868893916788758889294097615398394889513929893912989391658858298909639517889172988957391298939189739129893912989750929439156788298678829895391298939109788909294513967098298709829891396709488092987092982909895391096788298939167098092980978298952909473916588298939168893971582989129892909475391629889613929891392989539168893961298918957391629829893912989713962982989391296889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847680.mids PN4.CrossLeaf.Archive.CrossStrict3847680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847680.numeric) 75 107)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00354.records PN4.Certificate.Domain.DomainBlock00354.all_ok 1989 59) (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 0 96))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8504
namespace PN4.BankArchive.Chunk8505
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9254546; DFS class starts [3847862, 727136, 52342]; lengths [386, 197, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(-8192,0),(-4736,0),(-4736,4736)]
private def inputKey : Nat := 37316124044318315795489532637005305977210281291438561761777663156913556176896
private noncomputable def shape : Shape := (BankGlue.unpackShape 1165 0x7209543617290982948891729588295809896127909488748848892170954884880954884889170948845880989361709298290989172909829098916279094887098098270945885880954884887098095889461375298294882958488279548098098758498584889317529098290985290982909891275094880948850948809488754884809854880989613752982909829580987290982095488488509809891375290982909829509809488720945885880958820954868846886885098094889509416347887887488288375885887248882488891630982788837098288728820988909463154788874884889157488288748828893517488288917428809820984889175288248848852882488896135788709809872098825880989135709828870982098098720980982580985809892509431629758858829758858891267094889709548848850948809867488588754884885889316295788788297580985889126709584889709548848850948809488670985809875098098509809890943612957887889172950980982958896127509809897588588912750948809488509809875098098580989361295788709809891295709809870980989162750948809488975098098509809827509488094885094880948857098098709809895094136748828872588828862788788724888288913625888278878862788827588878890946137582885882758858878891375288209885828872580985882588891635288278878827588588785883527888720988288257887098098587889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847680.mids PN4.CrossLeaf.Archive.CrossStrict3847680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847680.numeric) 182 74) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3847936.mids PN4.CrossLeaf.Archive.CrossStrict3847936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3847936.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848192.mids PN4.CrossLeaf.Archive.CrossStrict3848192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848192.numeric) 0 56)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 96 197)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8505
namespace PN4.BankArchive.Chunk8506
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9255711; DFS class starts [3848248, 727333, 52342]; lengths [386, 236, 0]. -/
def input : Box := [(0,8192),(5120,10240),(0,8192),(-5120,0),(8192,16384),(-8192,0),(0,4736),(-4736,4736)]
private def inputKey : Nat := 37316124046266622919711659382236887015656892600846267687443206696785762336768
private noncomputable def shape : Shape := (BankGlue.unpackShape 1243 0x7250943129760980986588098921760954884889609548848809548848891760948809488609588094889329170958809688921709645885889609548848809458858891709468886095880948890943167529098092985290982909870952982985290980929891267509488094885094880948879095488488675098409809850980987509809498509809893712950968809688912956098098609488098921760945885889609548848288094588588971096488488916509809488094889540931275809865888678848892176488488648848891748868890923170986889170986098098913678886788890941356728828827887886720980982098098270980987098098265788748809857488874880986578874884885488478809893512709868867880989167098209809820978809892710968891658098098967109891580989109788925094372916588588912965888927160954884880958891609588991765098098098658809893291765809858856886889217609548848809548848865094880948899167509809858098709858890943716295098098295809896129580989129588976125094880948850980989120958809588961250984809858098912909893716295098098295098098916295098098295809891627095488488095488488750980985098098720954888095882909895409371628828891628828891726588488688628828890931276885886788891267588878867888909471365288209885288288625809858825885889361582889158288916258882889213567887886709887098865788709809875809858896135878858788935189178891580989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848192.mids PN4.CrossLeaf.Archive.CrossStrict3848192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848192.numeric) 56 200) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848448.mids PN4.CrossLeaf.Archive.CrossStrict3848448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848448.numeric) 0 186))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 293 236)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8506
namespace PN4.BankArchive.Chunk8507
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9256959; DFS class starts [3848634, 727569, 52342]; lengths [725, 52, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(0,4096),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125206393883656122035352972994142045073130850893824
private noncomputable def shape : Shape := (BankGlue.unpackShape 1553 0x20173652098488209488409809825488408808850884886524098098488240980984098098245088088508808854884088836524088088408808842018818801881882018818801888245081880188188508808854088088408188088652401887818808840880882401798817887880188188401887880188824051881885178878817887885018818801881885408788088401887880887365288094885288288652488098240988098240985885098098365409828840928809288540982884092882886524098098094880942189189288094251891895885288288713645288028828850880288845288208808850880884652088802882882508808850880886508808852880883645288288582884508808858846508820880880528828852882886580885808813465201887880878820188188078878802518818853887885239838821887886502882880288288502882880288288465207818878488078878802781887882784887882057813888781885748843818887843888057838878388578438887843888650288288028828802588588528828834650288288208808805288288528828865288280885088288465021888218818820188188018818805218818821881885217888178882188781886508802882885028880288801763520988240980984885209882098488352882088852088820888365240888408882401887880884088088524088808824088088408886524088088408882407888088408808825048848804884885088048848873650980928850980986528809288509809288365094880942888509488094288865092880924884880954288842888713654288824884885428884288865428884288288425885885883654088802884884058858858865408884088288405885828858088136542088828842088088208884205885885088088528828846520880882088088205878857887880588588652882088825808858836540828808840288288088405288288528828850880884650288288028821888052882188825788783885885628808862880288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848448.mids PN4.CrossLeaf.Archive.CrossStrict3848448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848448.numeric) 186 70) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848704.mids PN4.CrossLeaf.Archive.CrossStrict3848704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848704.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3848960.mids PN4.CrossLeaf.Archive.CrossStrict3848960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3848960.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849216.mids PN4.CrossLeaf.Archive.CrossStrict3849216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849216.numeric) 0 143))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 529 52)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8507
namespace PN4.BankArchive.Chunk8508
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9258513; DFS class starts [3849359, 727621, 52342]; lengths [543, 199, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(-10240,-5120),(0,4096),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969978767938774211836596526951043690799109280645120
private noncomputable def shape : Shape := (BankGlue.unpackShape 1483 0x2176350942882188188092418817988479188169869852094884098097980924798791884798796983520488488048848804288218868824884885240880884088088042882884288288635024179881698841796987881698842178881788821698816888024179698786981697986984169798698169587986982417868878816098868841769869878698169869854201798788178880179878878188021698816988217888178880241796987881698698417969878698169798698421788788718816888216988163898688354201881880188188021881882188804216888168882168881688842168886188821886884520188188018878188201887880168886788852018818801881880218816888218868876352098098209488409809850942882882094880948835248809809488509488409288098365409281892098098240918909840917889091895409288288420980980928865409218918909288240918909840918909189540928189092884092818920980981763524098098409809842097969809798209698096985240980984098098240979809796984098097983524088088488240880688840880885204888088204884884088088635240179878878188016988168880478188169884788688204179698697881695879869847698615898188615809858818804719698169869869158884769861888615888188524071981887818801698818840781887880188788204719698169869816979869847698618886138881880471981698698169798698476986388863188878835240188688088408808824061888678880618886880467888618884688688524078878801888408808824067888678880168886884078688788068868876350924884884209809820980985092488809248848835092882098098509288092488488635094218982882409168890918909417889189509421898288094217889189218918935094288840928820980985094288288409218918909288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849216.mids PN4.CrossLeaf.Archive.CrossStrict3849216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849216.numeric) 143 113) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849472.mids PN4.CrossLeaf.Archive.CrossStrict3849472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849472.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849728.mids PN4.CrossLeaf.Archive.CrossStrict3849728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849728.numeric) 0 174)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 581 199)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8508
namespace PN4.BankArchive.Chunk8509
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9259996; DFS class starts [3849902, 727820, 52342]; lengths [506, 4, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(-10240,-5120),(0,4096),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391969978767938774211836596526951043690799109549084672
private noncomputable def shape : Shape := (BankGlue.unpackShape 1019 0x21763054288288248848798425885882858840258858828588052882882883452088802888058288588405288288528880588588364025188188518817887882518885188802518818851881882588588405218878821886882518885788805288288285884602578188781885788781882578488858850278188788278488788027887882886025885788188258858802588588258858873654280882882408884088088452882885828864250880885088088208858088425885088088528828836425088088508801888205888058858842508808850880882588580884620518885885018818801888250188188088051881885788862058880588588208850880887613524088088488024869848842882885420880880288288024879848842882883540288288208884028828802882885402882880884028828802882883154288288420888028885408808840880881452882088088508802888450288288028828850880881634520788808802786986882880528826886885288288420578878858850880788805288268868852882883425088068885088088520888028828842507887880688850880880528828825885883654028828802882884021881882880218882884502882882088088508802888645201888088021881882885028828802882884502788827888206888068885028828802888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849728.mids PN4.CrossLeaf.Archive.CrossStrict3849728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849728.numeric) 174 82) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3849984.mids PN4.CrossLeaf.Archive.CrossStrict3849984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3849984.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3850240.mids PN4.CrossLeaf.Archive.CrossStrict3850240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3850240.numeric) 0 168)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 780 4)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8509
namespace PN4.BankArchive.Chunk8510
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9261016; DFS class starts [3850408, 727824, 52342]; lengths [343, 18, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(4096,8192),(-16384,-12288),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609406067125297739129785878375904649642169204802381940801536
private noncomputable def shape : Shape := (BankGlue.unpackShape 721 0x0217635094880942888509488094288830528824884885488488052488824884884588588365402888028880421888288428828805248884288288458288588654028828802888042188821888428884025818858852882880528828858876354880948854884098098354884885488488365488409809845828858864528809850980984528828858098176352098809488520988094883528820888528802884883654288088420880880288852488842088808865428808842088088028885428828842088808876538832488842888358858488365488428885848865488428885488409882173645808808840888460588805888608884360582885880588860588588058858836058880880688688736458884884658858868834658088588608884605888588688716354884088845885883458884588863584884588834884881436580885808865808852880883658808860880883645808858845888465808858865888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3850240.mids PN4.CrossLeaf.Archive.CrossStrict3850240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3850240.numeric) 168 88) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3850496.mids PN4.CrossLeaf.Archive.CrossStrict3850496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3850496.numeric) 0 255))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 784 18)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8510
namespace PN4.BankArchive.Chunk8511
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9261737; DFS class starts [3850751, 727842, 52342]; lengths [629, 110, 0]. -/
def input : Box := [(0,8192),(0,5120),(8192,16384),(-10240,-5120),(4096,8192),(-12288,-8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887609798391970070113184903968177148203599070850528360638988288
private noncomputable def shape : Shape := (BankGlue.unpackShape 1477 0x0216307954216988169882169881698842169098698169588698216988169869875421881882884216988691882188698452188188210888160988688528821881688870954288288421886982818804521698816988216986981698698521881882109881698698452188188218816988528828188730524884884218868821881885428884288288054288288421886882188188452882885883054218882884218818821881884528828858288045218818821881885288281884528828858288637509428880924884885409288098409288092887540980980942882884509288092880958837509809488540988409809875409884098098450980980981635709428828840216988188218880218818828870942698698269869804216958869869188216986981698698426109888618882168886188875094288288094269869826986985402169881882188802188828804216986981698698216988169884216888618882188188735024888488024688688488428828850248884880246886884884288288354208808802888042688688218884288288542088088028884021886882880218882886357420988098420980980987409218980928840921898092887542880984209809809288542098098098409288092887354884288098548842880983542888420988098540988420980980982176304528828698582884288804582885884588834058880588840588808846302588588288025885882883058858805882886305828880588830588808876305488428884288840588808834588588408884360285882880588860288288058883602888088608886137054288842698828845828858840528828858805828858870548842882884588840528828858805828883475088028885088028887508802888058884750880288805828858870588805888173450880880588840588805888340582885880588840582885880588873548840888458088588345808858845088088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3850496.mids PN4.CrossLeaf.Archive.CrossStrict3850496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3850496.numeric) 255 1) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3850752.mids PN4.CrossLeaf.Archive.CrossStrict3850752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3850752.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3851008.mids PN4.CrossLeaf.Archive.CrossStrict3851008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3851008.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict3851264.mids PN4.CrossLeaf.Archive.CrossStrict3851264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict3851264.numeric) 0 116))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00355.records PN4.Certificate.Domain.DomainBlock00355.all_ok 802 110)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8511
