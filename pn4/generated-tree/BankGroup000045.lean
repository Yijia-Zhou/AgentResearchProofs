import CrossFrames0636928
import CrossFrames0638976
import CrossFrames0641024
import CrossFrames0643072
import CrossFrames0645120
import CrossFrames0647168
import DomainBlock00069
import DomainBlock00070
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData005
import PN4.LocalCapData006
namespace PN4.BankArchive.Chunk1440
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1570358; DFS class starts [638100, 141523, 5563]; lengths [195, 8, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-2048,0),(-16384,-12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532191466292545517781268024359720768986135110844741752734113792
private noncomputable def shape : Shape := (BankGlue.unpackShape 405 0x290539416725808850880882588588725084880885408388840888250880885088088672588588258858872508808850880882588508881672882887288288628788728828839416752882882588588752088088288528088288672858828875288828588167887588862887885143962708808870588808872058880548885882058880588588396287887288288394627088870880887205888058858820880588862887288288439167280880288875280880885028888672882887208858828588391628878868788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0637952.mids PN4.CrossLeaf.Archive.CrossStrict0637952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0637952.numeric) 148 108) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638208.mids PN4.CrossLeaf.Archive.CrossStrict0638208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638208.numeric) 0 87))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 211 8)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1440
namespace PN4.BankArchive.Chunk1441
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1570763; DFS class starts [638295, 141531, 5563]; lengths [86, 152, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-4096,0),(-16384,-12288),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439232457665403108688915941635151492397900649554968667704287232
private noncomputable def shape : Shape := (BankGlue.unpackShape 475 0x6294057691395993999769193999576919997691399390899507691939996971999017399973969897196999294057139624597999548947999247580899588475089995799939624599845895982475888588475899758991396993928871396429994259799579992589939264994789846958868598139995713960928902499745989929749993969204988047998498139939971390629499258854999628928588390268864885882868813908839905739146928598688462882886881399394887391462892888428699839957139462982809868839462982886881939873914069888408881399398)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638208.mids PN4.CrossLeaf.Archive.CrossStrict0638208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638208.numeric) 87 86)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 219 152)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1441
namespace PN4.BankArchive.Chunk1442
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1571238; DFS class starts [638381, 141683, 5563]; lengths [407, 118, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631616962853456199775910309288057936062781616840704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1049 0x39762940513969247598878847598978839692488488139694728829878839697885163993920788804789878863983928788163909839207898748893968788501396942888396881683942888683980139684883981693948839688294051397642510888108881508808858825881588824150880885881588841053883885386883828808588150880885886245885884150888858824158881588841508808881588839762848828418882688688139764215888510888828588425108888510838881088825885188842681588865885188862882858839764882848828488513962740588808804888740518818858805888045888488724015888188018884015382868838288588152888801588815888204188848840158881880188839762848824884088826886848813976204888401888088240188808840513888858805888260880488860488804588848839726886848828688501394627887887288288687883946878881396427887888472808828878839648874888013947682886886883947888139476828868868839748886294051739993976999173969997398951769997398917396999799501397993981769898013978939817398982940517392688649848939973928891739248848897398851739268860990883997392888173902888399739880517394288839873988173948897885173942888873988173988788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638208.mids PN4.CrossLeaf.Archive.CrossStrict0638208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638208.numeric) 173 83) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638464.mids PN4.CrossLeaf.Archive.CrossStrict0638464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638464.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638720.mids PN4.CrossLeaf.Archive.CrossStrict0638720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638720.numeric) 0 68)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 371 118)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1442
namespace PN4.BankArchive.Chunk1443
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1572287; DFS class starts [638788, 141801, 5563]; lengths [316, 174, 0]. -/
def input : Box := [(8192,12288),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476389336908574289577153863244959581777765198749696
private noncomputable def shape : Shape := (BankGlue.unpackShape 979 0x3917645290613993993915472899788488457888578886193993910548885880788788029395691881882939685882950439619817888396886498439188398039418883984529039154762088820880886088208808876288288628828847688688788574628828868288462882886828874688868488153976408884028880880468868868839746888088397546088028886808848850468886880880295391688688391882951397883978818398529039415687888578881883941578885788818829039418883948864029571399396999139789739892957169939997189902953919799391882957391899398540297139569429986883965489854888193992971395069888395088813993992903971458884881997391488819904297163988688199291397893984297139839818829178878876429051396874888396981398398516399397883969813983982950139488398139839801883984529013974568288856888546888688397488688139752688688088506888839728882901395788839788139788397882950139478883948813947888397880391883918864029517398978917898295173989818802951398818852917898291884052917396883987398829173988788529173968887882971888295013978981739888017888188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638720.mids PN4.CrossLeaf.Archive.CrossStrict0638720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638720.numeric) 68 188) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638976.mids PN4.CrossLeaf.Archive.CrossStrict0638976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638976.numeric) 0 128))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 489 174)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1443
namespace PN4.BankArchive.Chunk1444
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1573268; DFS class starts [639104, 141975, 5563]; lengths [707, 239, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731419742631631525617607326443435358632640030776322535679094784
private noncomputable def shape : Shape := (BankGlue.unpackShape 1891 0x1763902954670990897012398398392881288801284883981886017999188107239839588283987288288072839828972888467901989710398803988103988039886019918810728398283997880739839878829546807888680178888468078886801888390294576102394859843959839596882398394880239488394859828398102439598395978843959788395907681886887882394883948598023948598394598591882398394881602483984398398284880248398439839759882488483986023983948828802398394882839871063942882858845392883985239839078883928862839823983948806392848839458828588639839288106239848398439823985398862882848803962884886398398576102395688688395684088088684882398395880239588395684886882398398102395407688880682988407888029883954067283888721881388828188687880672818887218813888281886878840761881388868188768880672888712888188687882395883954088088488023954884883954107888810687888088410788881078888239839588106239588395488488239578848839745088850888488628398239839488062398395882395883974588588488628398239839817062395883954888392540888854071888807688884886283982398395488806239839588239588395488862839823983987063928588392548885418818848862839839285880396288285886288398294570612888128398283986818806188128886887016828398683981688801688688188576012839828818801283982839818801682886828868188071682839868288168868876818818839602945769018888769018988576919099976910888929548789478878902945710648848288688028688288188710482888028881895710628399239839868288026886398398286881069980887102398639839828688039288398108882945701888870888570168888870188887396029546179981739839839816098039788788683984163987398839816088039878868398295468188681884188168880294517639028883902848883902868887396883981739068288688390288873908839851763902858883902815888288390628828868839768288088173906288285886883902868883970288882945170688808878817039888788517680398806888739881703988088788396029547688871698884718897188929548848802945713988871088885713902888398188713988829457888571888788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0638976.mids PN4.CrossLeaf.Archive.CrossStrict0638976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0638976.numeric) 128 128) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0639232.mids PN4.CrossLeaf.Archive.CrossStrict0639232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0639232.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0639488.mids PN4.CrossLeaf.Archive.CrossStrict0639488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0639488.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0639744.mids PN4.CrossLeaf.Archive.CrossStrict0639744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0639744.numeric) 0 67))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 663 239)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1444
namespace PN4.BankArchive.Chunk1445
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1575159; DFS class starts [639811, 142214, 5563]; lengths [199, 67, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-12288,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134956476297991662444533236602186596932422048514377281536
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x173960529460188817088088708886018980178878818842918829681882945680888568088805294715063984839868803988503968839839810548398858805398881705639839868868539880539688398568887039568883968803958839842915788878829175888758882954710688808818871068880688810888478871888390642957188982957108889789452971088882978852971039880881882971888629458858842957888295788873960294517688881885168788398178882945885188805294173908839873988173906888390887398842918829178878829451788885170888818839064295882957898452978829852971888298642982958842958829588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0639744.mids PN4.CrossLeaf.Archive.CrossStrict0639744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0639744.numeric) 67 189) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640000.mids PN4.CrossLeaf.Archive.CrossStrict0640000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640000.numeric) 0 10))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 902 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1445
namespace PN4.BankArchive.Chunk1446
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1575690; DFS class starts [640010, 142281, 5563]; lengths [622, 188, 0]. -/
def input : Box := [(12288,16384),(0,5120),(4096,8192),(-10240,-5120),(-4096,0),(-16384,-8192),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420134950490078630401195936614860788439064333267065771159552
private noncomputable def shape : Shape := (BankGlue.unpackShape 1619 0x51396702945610588808810275888739839828788023987398398287886190399910739828978803978878856188140288882848861981488398295468018886818846801888688029546971098088969719994769109889769189929546888478887029451607239458884395688839588239588395488872398394882839870239450688885883945062878872818828868806288728886885688823948839458880239458883945788858823983948867203948880394588839802398395882839870392458884510688881088851888239839488039248845885882398398107623983945888392458885406888848863928488392588548887628398239839588628828398703962848824884588862839839288039628828588396885164039287882878839843907288288788390788863942808828839742808884028888143960887088839688394076888788688294501672888728398288672888728398288618871888017682886887683986887681881885160288807888607888708880168788398188029457106283983928868288039682892868810999710396886883902888188571396808839688198713908839818829547108888718884718887188839762905416839028886839816839884160883907888683981683986885468188688416888188290451396728048880288872088041888802888397682886881397068284886880286888397688851396287887284882883968788139768808839788451768039880688876888170398887885168788788139839860295417698981884178981982954884880294517390288897398817398985173988817888295471888188478818817396029456088013987881886885684088882945688858805294176053988850398880395883987390568888390883947188188188429739818829398295470188818876888478883906295471889789478985294710398839818871888294788788629458858829547888488397602945169088398188516983988295418884880295413970888397881397883984178878818829451788818851888062954789188488295471888718884788865294884298298295488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640000.mids PN4.CrossLeaf.Archive.CrossStrict0640000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640000.numeric) 10 246) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640256.mids PN4.CrossLeaf.Archive.CrossStrict0640256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640256.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640512.mids PN4.CrossLeaf.Archive.CrossStrict0640512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640512.numeric) 0 120)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 969 188)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1446
namespace PN4.BankArchive.Chunk1447
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1577311; DFS class starts [640632, 142469, 5563]; lengths [0, 1, 0]. -/
def input : Box := [(8192,16384),(0,5120),(0,4096),(-10240,-5120),(-8192,0),(-16384,-8192),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734020512728808295829916138934980679645217282043381475729408
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1157 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1447
namespace PN4.BankArchive.Chunk1448
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1577317; DFS class starts [640632, 142470, 5563]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-10240,-7680),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429829928383689572869151363739844446543872
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1158 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1448
namespace PN4.BankArchive.Chunk1449
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1577320; DFS class starts [640632, 142471, 5563]; lengths [143, 125, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841943240791411540311628289787499720272739110063286156462678016
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x5290471639939839688163947908598759859088394598590883964085987598059828845985908871396798798396981396754984885049298428829804828842882885079489794897088048848839675985092890489288507997929808782884713993969916394590997959939495979099396459825985984599599713979699397991396759489205949995048990498857920984997904892983962458879088759954984985299297992904716398398398613954878088488395488839154888588739168883916578408808878488578088865784088878850888471395983991653948798398395488839654898588739188391567804882887808867888652879885782888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640512.mids PN4.CrossLeaf.Archive.CrossStrict0640512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640512.numeric) 120 136) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640768.mids PN4.CrossLeaf.Archive.CrossStrict0640768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640768.numeric) 0 7))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1159 125)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1449
namespace PN4.BankArchive.Chunk1450
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1577856; DFS class starts [640775, 142596, 5563]; lengths [0, 1, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,6144),(-7680,-5120),(-8192,-4096),(-16384,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409073664791268736254704540277255127939091263616658202624
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1284 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1450
namespace PN4.BankArchive.Chunk1451
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1577860; DFS class starts [640775, 142597, 5563]; lengths [503, 132, 21]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235514763036218245404610626319271011435119734972416
private noncomputable def shape : Shape := (BankGlue.unpackShape 1311 0x16739405927848188784868859278481887848188059271881648398398639839876886148085883881388388259718816482958848588648398398597188614588578388848358881485388848388394025941881678886788859468861788788178882594188167888688594688617887881598820591674398392950888439298392950880887439839588439839529808867394829088394829085883974829848290885916472939829395887295397808839829395a08847298295887295398398295398398647298293987293958829395884788739829398059641703885880388538887388308808817035885885378a7828837888035288288528828853aa3a288730858808588305885128881880588528881470858808588730858808588305885688805885688837480884808588478870880858859641753088838835a85887538885328883881753aa3a78aa73521a80882885287808828835a21a8a521a8a20884884157388388788738838817536a8608883688853aa3a6887350888528883562888688562888839740596288859288059627818878388288592678188867918984059628885962888059621394878839488314808848841881788788239838859621487398398483984158881573886897883788798218819863974025985982598591882059178398859178398805978138885971881638888420591486888591488805914868885914868882015939678488788593968815963948297883948298593968805916374884808874808848085883788487883688678885916473883887358858831528888528884388378588785883678886487884883974059859288059286882591885967989420688598059859820596188859618880596138888596138888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0640768.mids PN4.CrossLeaf.Archive.CrossStrict0640768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0640768.numeric) 7 249) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641024.mids PN4.CrossLeaf.Archive.CrossStrict0641024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641024.numeric) 0 254))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1285 132)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 443 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1451
namespace PN4.BankArchive.Chunk1452
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1579171; DFS class starts [641278, 142729, 5584]; lengths [394, 102, 14]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235514763036218245404610626319271011435119869192192
private noncomputable def shape : Shape := (BankGlue.unpackShape 1019 0x1674390592784818878481885927887848839025971881648293984886298859791643885388388485389864857888485882597910688885971881064888388608884390259418816398868859468861359887881598825948168885946886138881883902591643929078882973905888390588842939829753988053988398629478870588803988429829078885964137508885a088750888508887538885308883881753a0a28830a8078883a5a0a28875032882883288803883885023a8a23883a803288288328884153788788388578878815730a8028883a0a288730888308808875308808838850328882880388825910643982939848293986298806294888298596104378878837528885a8758858834878848788047887538883288288487881403888035788857888358884088057888588739459028828859026791898679188826886788843905928688259859839025961482958848298188596415888157868978857888188259618885961480588848886397402598591882598598205917888598059781648888597818842059188598059148688859188201596294878829488592985910888059164758838873588588328588285884788378588780886348848788388591604828788848028886088839475908820598805985987205985985906188982059168885980596148388885961888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641024.mids PN4.CrossLeaf.Archive.CrossStrict0641024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641024.numeric) 254 2) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641280.mids PN4.CrossLeaf.Archive.CrossStrict0641280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641280.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641536.mids PN4.CrossLeaf.Archive.CrossStrict0641536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641536.numeric) 0 136)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1417 102)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 464 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1452
namespace PN4.BankArchive.Chunk1453
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1580194; DFS class starts [641672, 142831, 5598]; lengths [309, 97, 19]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087453019213006202949258506406891510841980640709629893440200704
private noncomputable def shape : Shape := (BankGlue.unpackShape 849 0x3905742188179992139893188781882416397829098397829839629881396782908878089396297982984160388793498498039937998360888608794890983160878488087849806886788816078878488087886087848808874216888618818821398831886884216397852988395883967829886130788785880795887958930880878588310858881085880882139678548885883967858858831607858878548880858860878808861708805885488878085881085880885247188162978394882939788296398398713998129396794998392967888741786887969817838839841673098488304a9a42598aa730988304882489a408808863728921088808a78248848098378028828878482881673498834aa4aa379409a089784088836479289792987940999678428a2887942989274168881398841629785398398395883962988139629785885298839296788874168868817868838846175388853a4aa308848835782808878288785284888153780887848838835780888578488816375885a48875885a4883578488788578489798367854a848857848886758854a84885784888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641536.mids PN4.CrossLeaf.Archive.CrossStrict0641536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641536.numeric) 136 120) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641792.mids PN4.CrossLeaf.Archive.CrossStrict0641792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641792.numeric) 0 189))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1519 97)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 478 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1453
namespace PN4.BankArchive.Chunk1454
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1581044; DFS class starts [641981, 142928, 5617]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-6400),(-6144,-4096),(-16384,-14336),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548405603354132828427812482219271811646535729989963597035364352
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1616 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1454
namespace PN4.BankArchive.Chunk1455
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1581046; DFS class starts [641981, 142929, 5617]; lengths [264, 178, 99]. -/
def input : Box := [(8192,10240),(0,1280),(6144,7168),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548405603354132828427812488865513201381193313575738359794393088
private noncomputable def shape : Shape := (BankGlue.unpackShape 1081 0x054167392904598597818845978a59a392940591649a868859a0591a396a8a39729048688459865988290459865918884596a859a39672904598598459859188290459188591396888459128a859a729048848188290485984598596881397629047859188785984759859a7859a290478884785987959862905941aa1a39a59a290459618885961889459a59a396729045987859845918878598290594139688813988594aa729048841888290459859859418818841673929504878188478aa07848848a392950461a8188aa0461888aa73950294882948688068829488395290486188846a8a04688629882948a639729504884878808784882905418813968884816888541a8a4188a3972905885488829054888548688488176395290478a788a29047888a3950429882947888048829488639295aa39529064a88a29064888a39762950488478a8048848852908488290886295041a813988a041a8188a295048846a86880688488541296739459aaa739459678885978a39459aa296739459188591a8394591a08859a3974598598459188591a812976394a59a39459a5978a6a394a59a293976459a718859a4159881785988659a459a591a8416729395a4aa29a729395467888a4878829395a4aa6729395418878a48781882939541a088a41a8a3972954818848829546881a848618881762939a392954a78a47888629a2939a73929654aa478a78854188848862939a392954aa46a86a8)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0641792.mids PN4.CrossLeaf.Archive.CrossStrict0641792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0641792.numeric) 189 67) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642048.mids PN4.CrossLeaf.Archive.CrossStrict0642048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642048.numeric) 0 197))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1617 178)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 497 99)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1455
namespace PN4.BankArchive.Chunk1456
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1582127; DFS class starts [642245, 143107, 5716]; lengths [485, 86, 272]. -/
def input : Box := [(8192,10240),(0,1280),(7168,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548405603354132828427812488865513202619152242327050113274372096
private noncomputable def shape : Shape := (BankGlue.unpackShape 1685 0x05461703459288728859a45928827859a785983459aa459aa034592aa59a45920688aa59aa3704598178884159a28817288a28804591388859138a8459aa7045978875985912888459782188a75928859a0459120880882885912aa2388088459aa1703468828842882688834678a86a7984678598876886a803465988659a288465928886592a8288346a598a4659a598a307488486188874168881678a88461598288861a288128887048678884628886782598a798046598865918884659288598659a2598598731604728859a7859288a042887884762989a76886a860478188788471a8a78a048841786a887818861047288259aa72882598aa047598591288878591884759aa7598a10427888782884762888a72886a804786887884769962188a2997862598891630459a59aa0459a59aa304659a2886592888a046259aa2886259aa288a3604159a38598159a38598a0461888388421a8a21a8a604591a2aa591a2aaa04659128885986591a8846a2598a259aa467103572882488a278488788524788a48a278488784883a5aa3057818878857148881a488784188a054788782887848854782aaa74884288a1035a42aaa542aaa42aaaa3054138881a84188138885a4aa054126880882881a2388a4218868821a8a5a42aaa7310562888856a488678a80588564888810526888288546a8a648a805488854688678a864888310564288a48864888a05648888564188a488648a81054628886a8648a85aa0546886128888486885462888a46886a87631054a78a478a788a054884885a4a7881054a78a74884aaa054782887828847828885a4aa3105428884885a4a8058854798848810542882884885a4aa054884885478a78a488631a0541a838a438a38188a1a054aa42aaaa31054a6a864a88a054884885a6a81056a2488864aa288a0546288862888648885a6a4885416a73a426a088aaa67321a04598aaa2459aaaa730241881a846a8a241a8aa426597880880678a8a267088a088a3241a088aa4259aaa1a736a421a088a21a088a6a247098a7088aaa4671a35a271a8aa542aaa4278a78aaa7153aa3a46a8a35062aa4882aa607848828a088542678880882aa4678288876886a81a35a6a48a546a28aa462aa8a761a3aa13aa354aa40788a7828854aa47088a78aa)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642048.mids PN4.CrossLeaf.Archive.CrossStrict0642048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642048.numeric) 197 59) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642304.mids PN4.CrossLeaf.Archive.CrossStrict0642304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642304.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642560.mids PN4.CrossLeaf.Archive.CrossStrict0642560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642560.numeric) 0 170)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1795 86)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 596 272)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1456
namespace PN4.BankArchive.Chunk1457
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1583812; DFS class starts [642730, 143193, 5988]; lengths [340, 203, 19]. -/
def input : Box := [(8192,10240),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771280301368933390460040857800652763501308473077257191953555456
private noncomputable def shape : Shape := (BankGlue.unpackShape 1123 0x397054267813988867913983987987286996213988390882994672882139883818828872886213988318818828852467813988798796139839997468968964136888388137998399418982478613988876996139939997468868964138838831588815998488052641397608886290888397298290881397608886290888397299290884139881398864130788768964888708689086488830878870880864888317089086489907887864889710864889096991068964899086489943188188319879962413975886508888397588629881397508886508989397588295884317085880865888780887108588088106885688808658897310858808801881588588310598568980858801588588156488885689842391883188678882391893788788256412973968839648882939786881297396893964888392978648994139839813983986417392958839295883972982968917395299839295883972959829588413983981939956417360482894299a08864089088836408aa4808864089a9376048828986408928a976428828886428825980899173640799a9099640880888364aa0948964aa488376490999624098809a289762488094892996245980880aa28841637899838916783988396799964173560888688564888689536a8649a936488864899375608888564808986887564989856489964889731564a8964899564889815648996995648996893156a964899564a288964889156a86498956299964899431688861899317999798)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642560.mids PN4.CrossLeaf.Archive.CrossStrict0642560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642560.numeric) 170 86) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642816.mids PN4.CrossLeaf.Archive.CrossStrict0642816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642816.numeric) 0 254))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00069.records PN4.Certificate.Domain.DomainBlock00069.all_ok 1881 167) (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 0 36))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 868 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1457
namespace PN4.BankArchive.Chunk1458
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1584936; DFS class starts [643070, 143396, 6007]; lengths [0, 1, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-7680,-6400),(-6144,-4096),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235560435659276477434907540063920072269941436342272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 36 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1458
namespace PN4.BankArchive.Chunk1459
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1584938; DFS class starts [643070, 143397, 6007]; lengths [149, 33, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156801986289994680820136543382742397779815126961682648632680448
private noncomputable def shape : Shape := (BankGlue.unpackShape 363 0x625041783968881793968884178398817839298804178396888781396888417839887813929880547198136886088838871881308808689388471881368868838871881368860888388547188136288867828878288388791364884886792849879288382887418818841365888678588588388136794888678588588386880521487984884679188879169982418818846788878618892541689817988417888179885478613888971991699847861889786138888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0642816.mids PN4.CrossLeaf.Archive.CrossStrict0642816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0642816.numeric) 254 2) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643072.mids PN4.CrossLeaf.Archive.CrossStrict0643072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643072.numeric) 0 147))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 37 33)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1459
namespace PN4.BankArchive.Chunk1460
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1585302; DFS class starts [643219, 143430, 6007]; lengths [774, 72, 69]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548405603354132828427812488865513202619133353221412102441295872
private noncomputable def shape : Shape := (BankGlue.unpackShape 1829 0x210543962970881048848808829780883967291088829105985980882970880818843967291088829104885880887298290883976291588829588629105885488808829081885429396714888148598878148883929761488886159488488148884392967158881548848887815888392976518885886154884885885188804539629883967888539296788839678878845392968839296885392978839297868801543670812888014888124884859828870880814888670148881428828788288041598815928884125985982882159a8159a5987084818804818841288812868883760814888081886014888124884aa288081284888760418884128788288178288804881428888601459288592882848821459a59a4881a4598598014888214888146a868848843670815888015888152848848828870880851888670518885148788817888045881528888541288812aa2884128881288870854888054888548168884883760841888085886014888154aa48828488085148888760548885417888781884788805885488860514288388488418818851a2848814aa2848805148888512488488288286885436788867088081288878088376886088876081888601881284888081884367888670880812888780883768860888760818886018812858880818851436721088810488a088214598a4881a0488488721088810848882148088814088a088672145987859848841078878808817088a08821459088a485984159a59088a72148884108881088824188159884160888816a0880883762147888841a81a821488814088088488621a488a21408808881a0887621478a78a48841a780881a78a214788884108a08810888621a4598598a21459a5984881a408808843678128887886728148882814859887288281488837628886281488828876281488828188621881459859882814888146735217888108a8281088852148884178881a8218848188312548a4885a4088a258854884882154088a48a54888541a088a4108881a088375128088818851248848a2881628888752188481088828488521488841881a8428828168883762154888854aa418885284882886215a4a84881a5a48852148881a08821881488876254188848854aa47818878852148884108887818828488625a1a4885aa5214a881a48a21488814aa488436781288878867281588821881548888718812858883762888628158881288876281588828588621588815488882815888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643072.mids PN4.CrossLeaf.Archive.CrossStrict0643072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643072.numeric) 147 109) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643328.mids PN4.CrossLeaf.Archive.CrossStrict0643328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643328.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643584.mids PN4.CrossLeaf.Archive.CrossStrict0643584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643584.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643840.mids PN4.CrossLeaf.Archive.CrossStrict0643840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643840.numeric) 0 153))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 70 72)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 887 69)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1460
namespace PN4.BankArchive.Chunk1461
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1587131; DFS class starts [643993, 143502, 6076]; lengths [120, 28, 0]. -/
def input : Box := [(8192,10240),(1280,2560),(6144,8192),(-6400,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232625186658885819136323072100518340554545614769607297070492835840
private noncomputable def shape : Shape := (BankGlue.unpackShape 295 0x2051643929839298488486881643978839788488468868851643929839298488486881463929896392978884868805614308878088308878088438838841881886143788780883788780884388388418818856143768928872884828837288286188972869928610888843878838788413998139886143785887588568983758856888756898528689843878838788413899198)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0643840.mids PN4.CrossLeaf.Archive.CrossStrict0643840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0643840.numeric) 153 103) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644096.mids PN4.CrossLeaf.Archive.CrossStrict0644096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644096.numeric) 0 17))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 142 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1461
namespace PN4.BankArchive.Chunk1462
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1587428; DFS class starts [644113, 143530, 6076]; lengths [240, 153, 16]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(-2368,-1184)]
private def inputKey : Nat := 26856453262958156801986289994680820136543382640985731796868249269444762691584
private noncomputable def shape : Shape := (BankGlue.unpackShape 817 0x39620457189129603983983982963983987188162957908882957988296398398571299812939048882939088713998129390689829395884578129088878102988298578291088878102988298057417868879699179994163729920a8a70880a28a73289289320890992089962379088088739830a904898327987992879488167499420a8a2388a7399342098a289429993246887886479a8498278608886794a879489741796987991785883884165738930a2990a97803883895783088099783886573993289280883792897985379299799388165738943aa3a8783488488537949979489378883657828488784885792888567828488799678288854719910362892996288932888026886388828871881024886438884892838820388803488884718901653888588658858816886887198105628828868852888035288828588285882054786129888769961298298947861588887961399398954786189978618894786887861888504769961367999999769961348993989479610989978619389907488641588389199489478618897861889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644096.mids PN4.CrossLeaf.Archive.CrossStrict0644096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644096.numeric) 17 239) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644352.mids PN4.CrossLeaf.Archive.CrossStrict0644352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644352.numeric) 0 1))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 170 153)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 956 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1462
namespace PN4.BankArchive.Chunk1463
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1588246; DFS class starts [644353, 143683, 6092]; lengths [626, 105, 206]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548405603354132828427812488865411790571115094508998898571307008
private noncomputable def shape : Shape := (BankGlue.unpackShape 1873 0x39204512967039459aa39594880a394aa70394598598394880394598a39485982967039485983980394598a394887390488803948598394881296705a394885394883980a394588a75039488398039839805a3948853948839829673905488880394588a3948873905888039548883985129706394aa39459878846395983983968806a394aa64a39a3945988297390645988488648883906a41881886488488129760394aa4395883983905488858860a394a5880395aa39548882973960458884880588863905aa488390548848858845129039768864888398290768868881029673983958875883982967887880296785887882968852910746883986439884887868807398398788102976488588645883985398829786882907398639839878805416a73a20a4598aaa67203aa31a4884598a0aaa72304188a14888045981a848188340aaa40a6a8a203aa43a1883aa43aaa1a7236a40a1880a860a4aa04aa4886a3a0aa26a3a0a4aaa46175a0a3a4288aa75203aa31a84883aa32078a1880a48a04288a284880a253aa348a48a5a3aa1750a3a4288a03a4688a348288482885a0a3a4288a7532048848840a8a04288a248848832088480880482884885203aa348a4883aa32048a84088a04288a482887165a3aa53a0a2488a340a2882088a0a428886325a40a80885a4aa20a5a4885a0a48835240a80884aa248840888520a4880a488204888408808861a3aa15a3aa35a20a4884aa5a0a24884885410736a24884aa6248598a24884598a6a3a248088a327688688764884886a48827868876886488488027631888388631a848834884886734188a4878a3aa73481884884318883a59827688688763883886348883880172463a59837888638838863aa43aa3a8263aa43a836888a273648848864888634a848834884887634aa4aa341a85984886a34aa4aa127438886388388736488488688634a84883488827388688763883886348883488840167352488a2848852488488488325a488a5a2488488753284882848832888532488a24884883284884886725388853488488388253488838853a48a34884887528388288254888543883884881673528885883285488828588375885288857888672858828538882588785880176254388848854a38843888524884388388284886253aa43883885a3a4885243883883aa23883488876235888534884883883258854888528886235488858853aa3488488235885885348848838817625885388852888623883548885882588538887268865885886285388828588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644352.mids PN4.CrossLeaf.Archive.CrossStrict0644352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644352.numeric) 1 255) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644608.mids PN4.CrossLeaf.Archive.CrossStrict0644608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644608.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644864.mids PN4.CrossLeaf.Archive.CrossStrict0644864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644864.numeric) 0 115)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 323 105)
private noncomputable def capPart : Key.Checked := (Key.append (Key.cap PN4.Local.CapBoxData.block5 PN4.Local.CapBoxData.ok5 972 52) (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 0 154))
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1463
namespace PN4.BankArchive.Chunk1464
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1590119; DFS class starts [644979, 143788, 6298]; lengths [206, 150, 16]. -/
def input : Box := [(10240,12288),(0,1280),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(1184,2368),(-1184,0)]
private def inputKey : Nat := 28948432108232625186658885819136323072100518239142497596510894883866622846976
private noncomputable def shape : Shape := (BankGlue.unpackShape 743 0x39205641297390893908929397881297399390882939788412988964129753988503988088293978812973958853983982939785884129881299398546129039882981886129078882903988198461029880888610297888290881880564176324808949a932899643a0a820a9a43893299973269969924894893264899648a842882860899173462099a962909996429a298499623490990a8a329498290997324886409989208964999326489964aa920699969941679993991678399836799996417563480884893893885643a0980a3889643880889735629898548985362848984860889368968817536996993689856349a0a288398634880888375289852608896996288975289852088609896088941699389954610732884893286489928932878828802388738848828788190886107249849823886349888728828802378887389398287881069989641057388388788538880578288788588107538885288857888053788788388528884188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0644864.mids PN4.CrossLeaf.Archive.CrossStrict0644864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0644864.numeric) 115 141) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645120.mids PN4.CrossLeaf.Archive.CrossStrict0645120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645120.numeric) 0 65))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 428 150)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 154 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1464
namespace PN4.BankArchive.Chunk1465
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1590862; DFS class starts [645185, 143938, 6314]; lengths [665, 74, 41]. -/
def input : Box := [(10240,12288),(1280,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-16384,-14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848212914235560435659283123574886464643284591305242972284928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1559 0x397620451782988178293988517829398878139884518818851881880547188132868826886883887188132868826886788838847188136288865885883887188136288826886883885417802888878128038888478103888878132880888205418817988418817988548188488504179689879163989841689817969980479699796138989461899791689862014529396780887882967398390883978852939706888601888829397608886018880884529398293968852939788392978814529039882906888529039882903988458858805146273108880148888310a880148a81887310a488088041881a848831a04888041a8a4188a2371881088870880488837148088814088a488740880188840188801a8837261488814888614aa48814088882610a48808810488886a14aa48872601488880188860a41888014888148882601a4881488801488886a0a1a84326886788826788867810888788327887188618882786887618886104888818814673251888510a8810888205888504888048883201588818851a08810a882051a8488588054188a48a548a48837528148882882518885148a81887528480882882058885048a804888736245888541a818848825885488862054888850a48804888250888504888088362105a858808851a08801a81488825108888510a88108886205a1a85880a5a148882051888850a188014888843678281887886728588281088828785883728688628188288726886188862810588882858851402678838867388318848873883882688678878820378688788388073688688361488886188873883884208803868882388308807888140627838873883588588238837887886287882878803672882858828788728688628588288238867883884036882868828688328688028788820514629398862939884881463988639298848851486898148688805416328788278878488963888163728828699728828608999638288964135798875885288838813758858875289852988382884188139985416028388886881632808802888968846103888886130880888188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645120.mids PN4.CrossLeaf.Archive.CrossStrict0645120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645120.numeric) 65 191) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645376.mids PN4.CrossLeaf.Archive.CrossStrict0645376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645376.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645632.mids PN4.CrossLeaf.Archive.CrossStrict0645632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645632.numeric) 0 218)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 578 74)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 170 41)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1465
namespace PN4.BankArchive.Chunk1466
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1592422; DFS class starts [645850, 144012, 6355]; lengths [517, 42, 1]. -/
def input : Box := [(8192,12288),(0,2560),(6144,8192),(-7680,-5120),(-8192,-6144),(-14336,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409076657900950063777290305232403297721834298109218283520
private noncomputable def shape : Shape := (BankGlue.unpackShape 1119 0x06173954028788287880728826188188651888588278168868878561888688428802887828853942048618884861888048658884865888026175483988548398488739854839881573984839878839788657418810838838841881308808838874838848138885317887884878188784882615748298482939878488754888485293988154878398488548788865417887887138838813a288388478871881885418817838878848788394208808820657888856188880657888856488883975420880882078188788078188781884820880885420188188018818820163978839839816784883983980163788788388638881654878388488538886388840288820168881880618886883915740288802688688628884260888088062395885388828862518885481888288748088428802886887540880288288480885460888062888268861888486088861753940287882880278518887856188882788785688839408802888543902486188848658882488486883902615478870880298848788548788488154878885487888654178878817388308808870880388841887818854188178878848821605488885886886541880178881884818854818884390288839025688856888285887395402888021887818828848028883954028188288021652988881654878885488865888218816588884088028188288157394088028688288439068883902618886548889286887394808843983908839754088028884885408802868828848088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645632.mids PN4.CrossLeaf.Archive.CrossStrict0645632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645632.numeric) 218 38) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0645888.mids PN4.CrossLeaf.Archive.CrossStrict0645888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0645888.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646144.mids PN4.CrossLeaf.Archive.CrossStrict0646144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646144.numeric) 0 223)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 652 42)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 211 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1466
namespace PN4.BankArchive.Chunk1467
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1593543; DFS class starts [646367, 144054, 6356]; lengths [715, 107, 54]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694499441999669468751808805192726033351805507874523183440748544
private noncomputable def shape : Shape := (BankGlue.unpackShape 1751 0x7139507428688283884216539888639886531881888538882165398858839688653188188388385887428588285882415688868815639888395884651793883888518885613883883886388804782887828847828878288395240781887818807818878188047813888781388874884163888813858882408808804884878813950246175390788298398539290488a3908873952908883952904884882981573908839082987839839758852908886715394082987829839839529488815392904a8a394088839529048848829817539088853904882983983975885290888467531028878a08810288784880878488318818851304288288a04288288a3048841881a804828842882aa310848808810848808857310888108808831086a8088106886488808688738831881886753104884a8084881078488a04884883108881088853104a288a04884aa1a04288288a31084880881084880848875310888108808838853106886a80881062888a08648883188188241675293948839852939a3929857392983929488783986753929839853929481a8392985397829839788167539294a83929853929a3929488573929839294887398398763952948883958863952941a81a82983952948884657137088a478aa3728842882884788782881a341a288a420885a8a71358883881348a48834884885713608884883688488136a4884688a364808884865a887388138838867513aa347828878288478a78a3148881848851a34aaa134a5884a834588845288858857314688848814688848813aa34628886288846a86a8731881883188188042657188188857888657388388857888256718813988781886788856738831881887886788824567188188188688567188139839818867888456781887886885673883188878868839520413967852988788396881396758852988788396788841673983929588397883968813976588862958858839788041637850888750888508488837887858836886788813675885084888788765088886504884288288088508883678887688658884167352888528885314828884288281883883578885784888367888678588588167354888528488835218848885248841a81a8288378528887588528688836788867858878824016588881658888016788881678888046157888838861788838846158885886157888851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646144.mids PN4.CrossLeaf.Archive.CrossStrict0646144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646144.numeric) 223 33) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646400.mids PN4.CrossLeaf.Archive.CrossStrict0646400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646400.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646656.mids PN4.CrossLeaf.Archive.CrossStrict0646656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646656.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646912.mids PN4.CrossLeaf.Archive.CrossStrict0646912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646912.numeric) 0 170))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 694 107)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 212 54)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1467
namespace PN4.BankArchive.Chunk1468
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1595294; DFS class starts [647082, 144161, 6410]; lengths [155, 14, 0]. -/
def input : Box := [(8192,10240),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771280497531355776647068416845553385278286924260408151492288512
private noncomputable def shape : Shape := (BankGlue.unpackShape 337 0x3971502467888786884678887868846782858828872886218858880288428828850428828824884688788048828815062439518881539788839588453788781883887538885380888248399483886241578398839588157839883958845317888781883885738831881887882458818845889062488488288642882882885026418813988488641388838188488246139888613988864138881385883884880624888826488864888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0646912.mids PN4.CrossLeaf.Archive.CrossStrict0646912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0646912.numeric) 170 86) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647168.mids PN4.CrossLeaf.Archive.CrossStrict0647168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647168.numeric) 0 69))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 801 14)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1468
namespace PN4.BankArchive.Chunk1469
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1595631; DFS class starts [647237, 144175, 6410]; lengths [618, 68, 21]. -/
def input : Box := [(10240,12288),(0,2560),(6144,8192),(-7680,-5120),(-6144,-4096),(-14336,-12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763848409076657946622686842168475508241621735414162734763239424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1413 0x176395024781568885398878153988398748845617883881886885167838883868861888247818878188748845188851838880248788784882488788395024786897868978648882488478878804882886395024165729039882903948839872980298857293982903988780886752939885290398829088529783987881756293908839298639886529039a398290398852939088398739529688862953904888398539298398456710378a48a3488488302882880488810a34aa4288a034288a4288a3284884828817308808843088803a8388730880883064888804888671088388104838838830880887188183885761340a2880a804a84883428828804288828813408884883488488610a34a2882488a3204a84880a48802aa284881340a8088048848832088488048828867134888388134088088088304888048887188138838824106578885885880658888107529886298878807298629882984560173883288488782881783887880178388788178886718801888108885071628886388861238838828388128838817868867888716886886018881880245617888188688516788867888688456781887888567818878868824518885188845688856788883950264157888539881578298839848864517883881885178689387881884882461888618886451888518884880624884888248868839675204781887818848804781538888781388847818878188204888048848852041673982958839588398139729862988392984106888813988041657380883280880288878388537887808838836788867888167352888528885328088208804888388357888578288836788867858858841560788808868863888167588053888853888386880241588816588884156888815678888688248841881588875204884880468878848820880885204618881688848806415388881388848864188188820488806888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647168.mids PN4.CrossLeaf.Archive.CrossStrict0647168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647168.numeric) 69 187) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647424.mids PN4.CrossLeaf.Archive.CrossStrict0647424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647424.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647680.mids PN4.CrossLeaf.Archive.CrossStrict0647680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647680.numeric) 0 175)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 815 68)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block6 PN4.Local.CapBoxData.ok6 266 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1469
namespace PN4.BankArchive.Chunk1470
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1597044; DFS class starts [647855, 144243, 6431]; lengths [143, 165, 0]. -/
def input : Box := [(8192,12288),(0,2560),(4096,8192),(-7680,-5120),(-8192,-4096),(-16384,-12288),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209597805103265915333192992575022225591394774798540753489387520
private noncomputable def shape : Shape := (BankGlue.unpackShape 615 0x750429679391598498929796391508808858894296791394959839992979639158899029467939158989796391588894296793918892979639188952940639174598590884659896059859809974908946896028999391487889613947598598759608885960889394759808875982088598139487993948906391750628886284998062888629896052489489248948852489498294890588589705629998529862989065299298962589599939176896897996139756208908996029999652904989092899397520896992098699250990885609896098939179979940296391574808848608987848857488488788391588829613954788788487893954878878839198290639175068868985602884899608897508885608298883915995886391576088960289897885729828699788399)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647680.mids PN4.CrossLeaf.Archive.CrossStrict0647680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647680.numeric) 175 81) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647936.mids PN4.CrossLeaf.Archive.CrossStrict0647936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647936.numeric) 0 62))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 883 165)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1470
namespace PN4.BankArchive.Chunk1471
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 1597659; DFS class starts [647998, 144408, 6431]; lengths [593, 126, 0]. -/
def input : Box := [(8192,12288),(2560,5120),(4096,8192),(-10240,-5120),(-8192,-4096),(-16384,-12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194733628193870255284429843220663647422027881122397382745546752
private noncomputable def shape : Shape := (BankGlue.unpackShape 1437 0x396729504173983964828848878396881793962488098082887839688417398396482884887839688173983962878588285987839288047139881396588839871398813965288858839688417939658887939871398813965885883982954013967420880882108880159881598842108880188159882105985988105938859388088740882088085984280882108880188159883967284882848874882881396724808845980598598240880188840188801593888159884728828088728598208801598818839672848828488287880139762104884880880145885884881548848848820158881588805188851488814888621045885839845885880488488104538688386885387883878854386883878688438688378878688043883885488488210588588088015388638885881548848688588396728108882188108887288281881397620148881880154884885881548848882105888851088810888620145885888148880154382883828788438688382878854884881548388483885882015888188015488488588154884888396728188281088827887818840139675482808848845288852108881088828188754828885482884883967588482887881396754828848854288208801888480887548885482884883967588285887880139675214888048814888248808852104884880881043883868843883868804888214888014888148887520880882885210888018816888280883967285882851888758828813967520880148888280882501488880885014388388814888014888875280882885208801888288396728828588782887502941679398939839179689829416993983917997990294396799939796892943961999397918829540163974884889639891639487828839863988016397082982088089939678891639728920985098839939628894063917888398613954888398398039617588528887881893916578889688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0647936.mids PN4.CrossLeaf.Archive.CrossStrict0647936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0647936.numeric) 62 194) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648192.mids PN4.CrossLeaf.Archive.CrossStrict0648192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648192.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict0648448.mids PN4.CrossLeaf.Archive.CrossStrict0648448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict0648448.numeric) 0 143)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00070.records PN4.Certificate.Domain.DomainBlock00070.all_ok 1048 126)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk1471
