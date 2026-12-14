import CrossFrames5089280
import CrossFrames5091328
import CrossFrames5093376
import CrossFrames5095424
import CrossFrames5097472
import DomainBlock00516
import DomainBlock00517
import DomainBlock00518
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
namespace PN4.BankArchive.Chunk11424
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12420219; DFS class starts [5089719, 1057500, 63000]; lengths [663, 200, 14]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(10240,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820244607581414590851221479370285093493473463389600628736
private noncomputable def shape : Shape := (BankGlue.unpackShape 1753 0x3671042569314878948810988693178981885693088869388256931709482989709488901991789869317098975889019918856930721998288278880728888693027888808824536908883698853690718898690883690789884538885368088836888094523888288523691898368882369883881092945885388809452988529829871042534167887088868788617028880987098817025888288028887098098106487894878868788609809831674808809874808848088678874809881068788688687885347688876088208882688088076848868868837628824888268880687886882536170425698858852a69a269a698425888253698838858809429829870945885328882880948588710425a38854838885a2a3a088425388858825a3a853a8388094528885321890982882388810425789858852a7a927a97894258882537898388538880945885328883880167429852982989742958852930a89293894298529829896174832989488748881742983298948298748389488376150482882880885098815042882388824888028885094880981609588504828828808865098850988017654888548298869548889761881588816888532760418915889481880415889512308888912889418815885880648199418951891896488481880761891488961991897618818868188076214889821485889189261991488968826788718887688837260588805189858806886882068588688068880762882588868288768882453067884871888688068883067887886880688853067124888488129887124858848848358881248884858867188871881880678871881886883076188158886818876888076888845302688880883028888530276818868876888278880268888302768888288088094523109898309882318983098852310968891098930918909823109891893098810245734188691880199897316988188957369109298094880199681889731096986958801998945732888973889573206848868806888026888897320888088924537088983789853706918889708893706988984538838853708888378880954238882371899837888428823883880167429538982953690889389974295306888930889295306788729886889307688889294588537899389961729488298734889588172934858892948873458858893548889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089536.mids PN4.CrossLeaf.Archive.CrossStrict5089536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089536.numeric) 183 73) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5089792.mids PN4.CrossLeaf.Archive.CrossStrict5089792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5089792.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090048.mids PN4.CrossLeaf.Archive.CrossStrict5090048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090304.mids PN4.CrossLeaf.Archive.CrossStrict5090304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090304.numeric) 0 78))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 732 200)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 536 14)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11424
namespace PN4.BankArchive.Chunk11425
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12421972; DFS class starts [5090382, 1057700, 63014]; lengths [421, 89, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(8192,12288),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614426060640263757544144250435412155811285415510016
private noncomputable def shape : Shape := (BankGlue.unpackShape 1019 0x45376041891258889124888488410288809801258889125888288041288961991288912688864884828807641891288941891258889619912889761881288816886883760124888912882880421898215889189124858882488806219919924818918912684888682880761288912488896199218918976188128886188188537061245698693885692388869320888088458858891245234878883882374888088388523017889187880768888018938823071688918918788071898788318098088458852188821888961245885808848824588588488124583885302888830288884858824583885309883098845885880619912458789572388897230888894858891264858845885886848862488824588588488076214588588914889214583885308883028888914858896199214588588914889761288288214884881886188128828837062145693888569320888869388915488488921452378808838832788808852307189189187880768888318098088230788788088318889145885218882889612458858858824858858812453888530288883088858824588530988388548848806219919921457898572388897288991485889126488458858868862488824858848807621458858891588921453888530288883889154888962199199214588588915889761288288213588838818861881288288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090304.mids PN4.CrossLeaf.Archive.CrossStrict5090304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090304.numeric) 78 178) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090560.mids PN4.CrossLeaf.Archive.CrossStrict5090560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090560.numeric) 0 243))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 932 89)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11425
namespace PN4.BankArchive.Chunk11426
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12422991; DFS class starts [5090803, 1057789, 63014]; lengths [344, 11, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614426060640263757544144250397633223948328388020224
private noncomputable def shape : Shape := (BankGlue.unpackShape 709 0x2453067148288488148887145882588848588418812885886718887128881880671888718818868788306714828848812988714288238884828812488848867188871288818806718887188188687885306712458835888485884588238881294884829871245388388350788806888588458853883884528828832588588288124588358884858842882388867128828812988712348888328881288288061729887887129838912988768883067124388588485884288238881294882987124358883506888088588458853888234588588488438835888125488488485885238882887612888123488883288861881288806718818871298818876888453071268886828812886887188188076881887883076188128828812886887681881880768818878853071268488688628824888126888628828812788876888071288688188188307126858868862882488812688868288127888768880768188188188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090560.mids PN4.CrossLeaf.Archive.CrossStrict5090560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090560.numeric) 243 13) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5090816.mids PN4.CrossLeaf.Archive.CrossStrict5090816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5090816.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091072.mids PN4.CrossLeaf.Archive.CrossStrict5091072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091072.numeric) 0 75)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1021 11)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11426
namespace PN4.BankArchive.Chunk11427
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12423700; DFS class starts [5091147, 1057800, 63014]; lengths [34, 29, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614426060640263757544144250397633944535263883575296
private noncomputable def shape : Shape := (BankGlue.unpackShape 125 0x09452316098098910989309687880982316098098910989360980978809852310967887889109893097681896880982310976886889109893097688688098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091072.mids PN4.CrossLeaf.Archive.CrossStrict5091072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091072.numeric) 75 34)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1032 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11427
namespace PN4.BankArchive.Chunk11428
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12423825; DFS class starts [5091181, 1057829, 63014]; lengths [126, 136, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,2560),(8192,12288),(8192,12288),(-2368,0),(2368,4736)]
private def inputKey : Nat := 37316315567779454098988523867677017748228674584703708666541543262278761070592
private noncomputable def shape : Shape := (BankGlue.unpackShape 523 0x1024537694109809810929809897061991996818893769109298094889701996818895376901991294858842982999701996198129889376910929588095298298970199619812988945731209809809688019918897312098098096880199188957301991269886288288061991991288688973026199199199126988682880619921991991288688924537069188698907688983706918869890789853706912982986918890768898370691298588691889706888945370188890883701888907898530712882889718890789837012882881889078980925437109899098317098990984371698997893710989971899453709890983709897895309789098370989098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091072.mids PN4.CrossLeaf.Archive.CrossStrict5091072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091072.numeric) 109 126)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1061 136)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11428
namespace PN4.BankArchive.Chunk11429
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12424348; DFS class starts [5091307, 1057965, 63014]; lengths [82, 85, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(8192,12288),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700525242922607177738973587955333957828171280695296
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x106745293069199892930691998952930691998929306971998899729453076189189681897688893076189189681897688895307612989129896199129897688688930761298912989619929876886889294530768898937068889953076889789937068889967542982984298293892954884887294530889308895308893078889294583895838960972945885882945885880974529389293892953893894529829829588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091072.mids PN4.CrossLeaf.Archive.CrossStrict5091072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091072.numeric) 235 21) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091328.mids PN4.CrossLeaf.Archive.CrossStrict5091328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091328.numeric) 0 61))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1197 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11429
namespace PN4.BankArchive.Chunk11430
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12424685; DFS class starts [5091389, 1058050, 63014]; lengths [62, 88, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378631709178241901615367170208229992074082827611907643374845952
private noncomputable def shape : Shape := (BankGlue.unpackShape 299 0x02456931097295698997092958891097298909788369170929549999709529899691097298909738999456930199127588978972882890721991991991288788369072199199219919912758997897258982886907219919921991991278987889245369071298298971889069188836907129858997188906917888894530691288288691880698830691278887886918806918889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091328.mids PN4.CrossLeaf.Archive.CrossStrict5091328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091328.numeric) 61 62)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1282 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11430
namespace PN4.BankArchive.Chunk11431
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12424990; DFS class starts [5091451, 1058138, 63014]; lengths [157, 131, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-2368,-1184),(0,2368)]
private def inputKey : Nat := 33132357876743462844657005196763029308313432859570532043464171790173206495232
private noncomputable def shape : Shape := (BankGlue.unpackShape 575 0x17025469310972958890975848890199175889788693019917295889758693989019917298978846931709296948997096943983989019917329899788693109729489970969439899019917329899788546932075819958875888071998188027199878828869320719919971888019918802719988288469302719919971998271888788027199878827888693207199199718819801991880271991997882882543690712988978969018883690129878978906918883469071298897896901729897398978940691888069188854368028888368028888436802788880883068278888088092945368883788853698830888709325469189169894691098916909895468098680984680986809825488488548848809294538838835888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091328.mids PN4.CrossLeaf.Archive.CrossStrict5091328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091328.numeric) 123 133) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091584.mids PN4.CrossLeaf.Archive.CrossStrict5091584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091584.numeric) 0 24))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1370 131)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11431
namespace PN4.BankArchive.Chunk11432
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12425569; DFS class starts [5091608, 1058269, 63014]; lengths [263, 215, 129]. -/
def input : Box := [(0,1024),(0,1280),(0,1024),(0,1280),(12288,14336),(8192,10240),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932579485912642191309045185344753020487738424930264565640347648
private noncomputable def shape : Shape := (BankGlue.unpackShape 1213 0x5436107524aa469a69aa97254369883a84aa548683884368a83a82954884838809754328883288843269882883269a680982885483298843298832988710a2a543a8aa09543218909828832a09821898432a0982a0983a2a09810542a7a92a7a9a254378983a0884aa54837888437a883a809543288832888432189788288321a97098828801675429829389429369893a9975429308893a93a95429832989294378993a99167329588932989732958488932948896735889358897354884809893584889361072a54a69aa972534aa488a54683886884a3a829548843883880975324884882883421a968821898428828853298834298298488710a2a54aaa095342a09821a9098428828834a2a09842a0982a8102a54a7a9a254a3a8a54378883884a3a8095342882884883421a97098821898428828801672953488934aa99729354aaa929354884aa991672935889329897329580a8932908896735889389735098488935889436710a24aa436588a068883a0a809432691a968588216989098321a9609809821a909810929437688883768a80880943296882983296878929870a1a342a095189189a421a9098092a801a9124aa437a08807a883a0a834217a997098821a970985984218909821a90980167329469aa9973a929347a9a9916732904888932989732904aa89329048889673488934889730948893098937601a912a43a0a894321a965895a921a909890a1a43a092a58991069a629435088908892a43a0a8960943529895899094352a7a8952889901763294a99a6934a99917632948993294a99632989329489976340989934098996348993409899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091584.mids PN4.CrossLeaf.Archive.CrossStrict5091584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091584.numeric) 24 232) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091840.mids PN4.CrossLeaf.Archive.CrossStrict5091840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091840.numeric) 0 31))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1501 215)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 550 129)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11432
namespace PN4.BankArchive.Chunk11433
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12426782; DFS class starts [5091871, 1058484, 63143]; lengths [404, 156, 34]. -/
def input : Box := [(0,1024),(0,1280),(1024,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932579485912642191309045185344753021725697353681576319120326656
private noncomputable def shape : Shape := (BankGlue.unpackShape 1187 0x5432607541891692889146923888692a8954819919975148881488488158488588075412358888912a0889142a31888a954189172889914723888972a8997154808840388802a88548843883098814588588548848806715848891997154884828891584889617887887158858818806271584889199718919927154838843088830288889145885889715889189267188871358883881886788788320671546986984692a8692a8919971542a08823a884aa915427898288427a9827a989671548848858488158858871540888402a8802888548843098838815488488584880617584889971548842888915848896178878871588588188026715834888919971534888340a808848891548848896718919971588918926738887318883886188788432076146952a82a8692a5889142a53a0883a088a9619914725aa588972a588997614032888803288884368883098814032a828838802a38832888340980984098098614808848814078880238888438837888076124888912458851881884889619914827898976188120488883488816886880276134088069884889134052888802a8288480889619913478970889488976189132488889619918927631888310888868318887681886883206714692a58999199714a991457a999976140238888943098891402a3589832888943098098961408894891405898943589890761426988991425188989961991425898991768489688768438896848902761430698889914305a958908899619914358989976189143889961991489927631888314894898638831888768188688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5091840.mids PN4.CrossLeaf.Archive.CrossStrict5091840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5091840.numeric) 31 225) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092096.mids PN4.CrossLeaf.Archive.CrossStrict5092096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092096.numeric) 0 179))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1716 156)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 679 34)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11433
namespace PN4.BankArchive.Chunk11434
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12427969; DFS class starts [5092275, 1058640, 63177]; lengths [361, 42, 16]. -/
def input : Box := [(1024,2048),(0,1280),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932579485912642191309045185344753021725678464215644840606581760
private noncomputable def shape : Shape := (BankGlue.unpackShape 837 0x235406712548834888584885488348881294885838871254838834aa488548834888354828842882885848812548834888483883548848858867128881887123888388128880671235848883588832588881293883298871235048884aa0588835804888088325848858488058881235848883588832588886712888188712883881884067123406988069a8048883048888324884880881293883298871230a48a048a8304588a80883240188801a8804858880288812340789807a9808830488883204888088088761288812388838861881288807612340a89489348983428894891234a94a9340a890489834205898058989402888916293882340a894893489863429898342889489761288812388832888618812888540167887329898678878816888016788732989868788188401678873298986788788788017638932989683897688688178883540267188871588588188168868827688880267188871058883881881688688268884027618810388838868188178878827688880276188104898348986188188178878827688885402688880268888402788880278888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092096.mids PN4.CrossLeaf.Archive.CrossStrict5092096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092096.numeric) 179 77) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092352.mids PN4.CrossLeaf.Archive.CrossStrict5092352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092352.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092608.mids PN4.CrossLeaf.Archive.CrossStrict5092608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092608.numeric) 0 28)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1872 42)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 713 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11434
namespace PN4.BankArchive.Chunk11435
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12428806; DFS class starts [5092636, 1058682, 63193]; lengths [23, 29, 0]. -/
def input : Box := [(0,2048),(1280,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932579485912642191309045185344753021725678464575938308354359296
private noncomputable def shape : Shape := (BankGlue.unpackShape 103 0x0932541096889109788941096889109788954091788909189409178890917889254109891098941098910989540980984098098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092608.mids PN4.CrossLeaf.Archive.CrossStrict5092608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092608.numeric) 28 23)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1914 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11435
namespace PN4.BankArchive.Chunk11436
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12428909; DFS class starts [5092659, 1058711, 63193]; lengths [130, 138, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(12288,14336),(8192,10240),(-1184,0),(1184,2368)]
private def inputKey : Nat := 33132389797807393532070053768816787599167803273301454812918375301815793106944
private noncomputable def shape : Shape := (BankGlue.unpackShape 535 0x1024573691092948809548990199169329896889736910929748990973989019916929869895731096929759896909758498901991693896889731096929499690947398990199169329896889457320619919961981880681996880268199688268889732061991996818806819918802681996882889573206199199681880681991880268199688288973206199199619919801991880269199688268889235470691298869897016929869869894706912988698970169298693981889450718898071889850718898071889845307268888808837026888880885307288888307268889808809324517098991709899517899710989945098709895709887098824588581894588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092608.mids PN4.CrossLeaf.Archive.CrossStrict5092608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092608.numeric) 51 130)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00516.records PN4.Certificate.Domain.DomainBlock00516.all_ok 1943 105) (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 0 33))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11436
namespace PN4.BankArchive.Chunk11437
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12429444; DFS class starts [5092789, 1058849, 63193]; lengths [58, 48, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(12288,14336),(8192,10240),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193624082185240900186357054850436394457314582584762052919296
private noncomputable def shape : Shape := (BankGlue.unpackShape 211 0x0167293546902988690884690788806929889972935406298729829829802968788298406298729829829802976888298929345072989870298895078987029889991672935889293897293054884888929305888967354884889358897345298298295889345885889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092608.mids PN4.CrossLeaf.Archive.CrossStrict5092608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092608.numeric) 181 58)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 33 48)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11437
namespace PN4.BankArchive.Chunk11438
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12429655; DFS class starts [5092847, 1058897, 63193]; lengths [314, 268, 21]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(12288,14336),(10240,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820244607627087213916099649646123417507053328015145582592
private noncomputable def shape : Shape := (BankGlue.unpackShape 1205 0x3716052469317092958897095693988901991738997889469302719919971998275888788072199828828899253469071298897899406918889954306828888990524376105a2a469a925a34698948954368a893489809534269889428893218948928810a2a5a34a904898095342a098921a9098321a948921890986109295489809534298948932988105a2a74a9925a37a978954378889738880953247899489218983278982880176529346989929348995293a92934a99695293478999293789991763295889329508889635298895329893897635889350988968358899432706514692388899148995142a318889914238889961504898853888150438893880288853489838806519919951472388899917489996518885104898388188076158891524898896199158897618815885881688688027615348988915348983489896199153489889761891588968189276388358886858876886889925340761253048988858853288838812530a8830489885304898885320489888328886129858812530888858853288887618812888618818894071683298968816888788995430276188158886818871881882788802788889960954231698983680988990953421097889091899421098909899106952473109692958869095789801991698899473206588519986858801998026888288999629543889925437069188698970889995437028888899609542989909543271899709882889901765293469088999529340762982982982989996952943708899999176293589929354899965298952938997635489993542989996538995348999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092608.mids PN4.CrossLeaf.Archive.CrossStrict5092608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092608.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5092864.mids PN4.CrossLeaf.Archive.CrossStrict5092864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5092864.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093120.mids PN4.CrossLeaf.Archive.CrossStrict5093120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093120.numeric) 0 41)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 81 268)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 729 21)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11438
namespace PN4.BankArchive.Chunk11439
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12430860; DFS class starts [5093161, 1059165, 63214]; lengths [0, 1, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(14336,16384),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614517406583291801338775424338573008937290842521600
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 349 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11439
namespace PN4.BankArchive.Chunk11440
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12430861; DFS class starts [5093161, 1059166, 63214]; lengths [354, 134, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(12288,16384),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614517405886393513884695927083439315540536505417728
private noncomputable def shape : Shape := (BankGlue.unpackShape 975 0x453061275469231888188692308880884692301998808869230199880889754884889972154231068788688096878801688918810388830980982301687889168868801688918801388931888423017688891788768880178891880138893188823017688891788768880178891880138893188891452180988218098852180988218098892145723188818897230199880889572318881889723019980880889914588588912765408808840880885403218888803218888843021888883021888886458858854088088408808876488458858868488762534888438838848823540980984098098458858845883588862458858882354884884884880672145388388538838891488921991997213540268888028884027888802788884588588914588588921543883884388388915889267138881887130488883488813888176888768883076215469230888388999154899921542301768889178878801788918831809801898999154218388899926199154723088889999169548999726154088995489915430218888899543098899165895489965489954899126548995408899685896254899589254899589076215438899915899215430288889991548999621991992154899915899762158938818821538893589818826188158958916886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093120.mids PN4.CrossLeaf.Archive.CrossStrict5093120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093120.numeric) 41 215) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093376.mids PN4.CrossLeaf.Archive.CrossStrict5093376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093376.numeric) 0 139))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 350 134)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11440
namespace PN4.BankArchive.Chunk11441
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12431836; DFS class starts [5093515, 1059300, 63214]; lengths [236, 49, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193820241614517405886393513884695927045660383677579477927936
private noncomputable def shape : Shape := (BankGlue.unpackShape 569 0x24530761235488488588358488832588588288123540768888076888840768888076888805488488835048884088088048883254884808854884882488488612934888293881234588588588345885888324858848828876128838812348888328886129881288388017629829868298678873898768818830761253489895348989532489889125340788894899534898953248948948991629589253489895489965329889532489889761238883288812358983883288861298812388835898017629829868298768348996887188188945301276488348886887688876288234888826886881278882788801278887688818830127658954899685897688872658953889688268589688127688887268882880127888768881889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093376.mids PN4.CrossLeaf.Archive.CrossStrict5093376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093376.numeric) 139 117) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093632.mids PN4.CrossLeaf.Archive.CrossStrict5093632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093632.numeric) 0 119))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 484 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11441
namespace PN4.BankArchive.Chunk11442
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12432405; DFS class starts [5093751, 1059349, 63214]; lengths [72, 93, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439234811614472108314231209076769501311984190289924755745161216
private noncomputable def shape : Shape := (BankGlue.unpackShape 329 0x06952437169092959969095298429929897019916929868389994730199126958882688688026199199199128828899247310969295489969095429899109695890968589994730261991991991269589826886880261991991991288688996295430697898088943076989808892453706912982986918890716888983701692986958916986989071698898945307128828897188907188983701288288188907188989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093632.mids PN4.CrossLeaf.Archive.CrossStrict5093632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093632.numeric) 119 72)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 533 93)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11442
namespace PN4.BankArchive.Chunk11443
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12432734; DFS class starts [5093823, 1059442, 63214]; lengths [38, 62, 0]. -/
def input : Box := [(0,4096),(2560,5120),(0,4096),(0,2560),(12288,16384),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700616588168723641596743319408115375258342170574848
private noncomputable def shape : Shape := (BankGlue.unpackShape 199 0x7609452369109891893690980982316909891098936909809890945231097688688910989309176888909823109768388688910989309716889189098960954293690988942937699989094523170989910989309789098237109899718993709890989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093632.mids PN4.CrossLeaf.Archive.CrossStrict5093632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093632.numeric) 191 38)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 626 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11443
namespace PN4.BankArchive.Chunk11444
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12432933; DFS class starts [5093861, 1059504, 63214]; lengths [38, 73, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(2560,5120),(12288,16384),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700616588168736934079525264603361117557422370603008
private noncomputable def shape : Shape := (BankGlue.unpackShape 221 0x10764295306919969893069199698994295306129789971298912989678872988930761298929189619912989768298688996945293071999789929370199899976429583899429530788893078889964529829894529389293899096742958894295889742953893899452982989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093632.mids PN4.CrossLeaf.Archive.CrossStrict5093632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093632.numeric) 229 27) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093888.mids PN4.CrossLeaf.Archive.CrossStrict5093888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093888.numeric) 0 11))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 688 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11444
namespace PN4.BankArchive.Chunk11445
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12433154; DFS class starts [5093899, 1059577, 63214]; lengths [479, 348, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,4096),(0,5120),(8192,16384),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905545388960830058448769780776177763667003405961805824
private noncomputable def shape : Shape := (BankGlue.unpackShape 1653 0x437610524369170958897098969109870988369170952989970958996910978970980984369701991880199869071998788369705219989188021998198690719919978895243690718898690883690718897890697888436907888088306971888698069889095243691896983691789969189436978883690986989105243167054828828854828828809529887054288231888824888548288288054828828852882886709548880958870954828848809548881607548889758887054829829852988054888588670980987095880983761052469388948995248948995094288991052435178889108889435788908899524308889438899509243889489916095298905247388994899524894899609529895092489897106529489952948996529895298960958909538991069529489965895298909685894376012889218880125888921588818860199288210880981088876012889188012889188061991288968188376052148991899125898258980521489918992514894899158980625199919925148999189126858968862882880765218989251489991589965288925189918976188128828861881288895243067128881887125888588128886718887188188067887188868788307615288952889152489895288961589815288958976188128858968188076188158986818876888430761881886818876881880768868878830712688868288126888688172888768880768188188188909542317680986889109893760980986809809823170968809891098937096880968809891609529437898370889890524371690929869098971096986809893710969529896909589971096980968894732608808818806886889730265895891991288688062882881889952437069188897088937069188698970688894370188897088937018889708899609542938829388909542371899789370989789237109899718993709897899716052943069788893069788899542938929389905294307681896887688893076189129896858976886889942953078889952930788899609452989529890945293899529389910695294370889937068889996542982989542938929389960954298298909452989529899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5093888.mids PN4.CrossLeaf.Archive.CrossStrict5093888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5093888.numeric) 11 245) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094144.mids PN4.CrossLeaf.Archive.CrossStrict5094144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094144.numeric) 0 234))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 761 348)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11445
namespace PN4.BankArchive.Chunk11446
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12434808; DFS class starts [5094378, 1059925, 63214]; lengths [701, 270, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,16384),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700616586774940358968542174056577026524441183535104
private noncomputable def shape : Shape := (BankGlue.unpackShape 1941 0x431706245697109838801998693718819807888569109388309809806919931698698188451098788109870988510980981098098245731026888809688012889188103888309809873120688880968801288918810238883883098098510237684886987688837888327688882883097268488826888097288810237685886987688873888327688882788837092688809268880972888541088709809810288809388417088873098809810728883880937888625403888031888840388803188838845808851881882543108807888088310288807288880188843108807888018883102888072888801888451881838851808818388069245710980989710983889571098309809897109830980989547891789709894718897188962458850880885488488245789738895018880738898548848876092453698836888536809883680988450983885309883098809245370980980983709809809853097189809830918909854370988830980984370988098309189098096245838853098837898458858824537898738885370988837098884588509873888071624503888038885036988803691998388450880388850199801998254037189883880312788891893188843071898188078883017889188018984501898018918850189801893889169254078980378988470889073889854088019984789078989176425885882588588245838858388458858862548848858824588588548848876452882882588588245838858845885886258488588245885885488488310762456910938830928809810936988369092880989451098098109809892451023768488698768869837887883276888827888309276848868878809278881023765895896987688698376888788327688882788830927685896887688809278889451023888809328881023888809328889269541709388973098098994710938830980989969541098709899417897098997624503188883180880889451881889245301288278881880188831028880278888018889451808818388926540198894019889450318888018388896458895418894890976245309883098894530988309889245309189098309178890989453098098309189098962543098894378989450983889245309809837098909894530988318989017624530691998088306919980889450388803888924530127888918801898301278889188018989450318988031898896924503719998388037199983889540199894019989917642588588924538838894588962458894588924588945889764258858894258858896452882889425885889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094144.mids PN4.CrossLeaf.Archive.CrossStrict5094144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094144.numeric) 234 22) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094400.mids PN4.CrossLeaf.Archive.CrossStrict5094400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094400.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094656.mids PN4.CrossLeaf.Archive.CrossStrict5094656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094656.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094912.mids PN4.CrossLeaf.Archive.CrossStrict5094912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094912.numeric) 0 167))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1109 270)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11446
namespace PN4.BankArchive.Chunk11447
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12436749; DFS class starts [5095079, 1060195, 63214]; lengths [232, 102, 0]. -/
def input : Box := [(0,4096),(0,5120),(4096,8192),(0,5120),(8192,16384),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905545388960830058448769785728013478672250419881721856
private noncomputable def shape : Shape := (BankGlue.unpackShape 667 0x4371602543697188806988310986909806919918895410987881098098925430888318889541881889025437120888682881288268887012889188018983127068880887088876098092882098098017268888917887889541738887388388170888732888388925431078887088801888310288807888018889451838895183889609524368883680988438831898909254370980980983097189809895437098878831098909891026954713883889713883288899695478971889962548088954889254738897388995488960925483889548890925473888370988895487889710652430888306988840388808892543071898788078883017889188018989540378883880189896425895892589589245308889538894589589096542882889425388958925388958910692547388973889954789789965248889254889548890965248889254889548899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5094912.mids PN4.CrossLeaf.Archive.CrossStrict5094912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5094912.numeric) 167 89) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095168.mids PN4.CrossLeaf.Archive.CrossStrict5095168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095168.numeric) 0 143))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1379 102)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11447
namespace PN4.BankArchive.Chunk11448
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12437424; DFS class starts [5095311, 1060297, 63214]; lengths [110, 120, 0]. -/
def input : Box := [(0,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841945594740480539936943557229117729186822650798242244503552000
private noncomputable def shape : Shape := (BankGlue.unpackShape 459 0x024537916409809298964809897916098960988379160929896094889791096896098098537961092948598094298298979109629890968837916092958896095298298979109629890968845379612098809819098796019980883796120988098019987960199808853796120948909809288019919879062199199219986288837906219919921991996128828821988790621998219986882453796018889790688837960188897906888537906129848896188907918879837906129829896188979018884537960888798379068887985379061881886880798837906188868879088)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095168.mids PN4.CrossLeaf.Archive.CrossStrict5095168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095168.numeric) 143 110)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1481 120)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11448
namespace PN4.BankArchive.Chunk11449
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12437885; DFS class starts [5095421, 1060417, 63214]; lengths [308, 80, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,4096),(0,2560),(8192,10240),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733745222125355555442094779940536013135890115215360
private noncomputable def shape : Shape := (BankGlue.unpackShape 775 0x2536174058858802583885882588588405828858288052483188848388234861888481883488825388348885838874098095828840958809528823888174098092984058288588052689826388982588588740980958840980958288167048582984880458852982984858807945885829878485886709809488709809837160425888253887985884288258880948298609482588809482986140258858825888025348786884818834817888188534888388253088838853888409288092538885881042588825638896895884288258858809458825888710642982989648848860948809816042982958842982980429829588482986094838909488536710248588824888409809840128891880125888912588828807419919942882158891897128881288488607481288941892158891897188128848807482884821898782883670124888912882880241891588914889124888248887021991991288802418918918912488828876012889188019986012488891288288021488918921888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095168.mids PN4.CrossLeaf.Archive.CrossStrict5095168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095168.numeric) 253 3) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095424.mids PN4.CrossLeaf.Archive.CrossStrict5095424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095424.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095680.mids PN4.CrossLeaf.Archive.CrossStrict5095680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095680.numeric) 0 49)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1601 80)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11449
namespace PN4.BankArchive.Chunk11450
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12438664; DFS class starts [5095729, 1060497, 63214]; lengths [710, 185, 32]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694501599786316082190096506943303439088413375764957473770848256
private noncomputable def shape : Shape := (BankGlue.unpackShape 1853 0x1704253794816898794818837941886188979048199857934888793482888257936410988109298098901991689879361094829809488901991689857932604888088608880628888793260488808806888062888842537988379088853883882537906481889807988379061889807988537802888837802888804253461788818861708805888785881780887884108881067888688609883467188108881788788671028880981025888288098170980288870980984106888098016782987989167888688534688627808808820888408806788883467882886270880880788827808808804688678878864888253641705828858805288248a858288709809588170527948882a7938825837988588052a48aa5238882a30a88709583288809532888321898288140795828878588079526388982a638897298528823689884709809870958809583288801647588582987529829852982930889479588795298298961748298485829878483891478878588487883671042579488793885882a795aa4258882379a790a83785888094328883258878828810425aa548a48aa425388348885882a35aa0588840953288832888093251a9a509809821588958871094298293880948329881042564889638895882a56a96a9425888235aa5885388388094588326588958828801674298293795889429358892935aa9794298293588991674832989432989329897488483298967488483098978488536207485818945818951891238889748588485818807481894818971881882074858845885818974884858807488481897880627485884588158897848189274884818978862784887882788832670418917958894818804158891523a08838823a838894188150880883588807481994189156896899748188481886071488914825888971881848807199481897818806724818948824189135888948189274819948189784882678481887886788842530486788848804888304688678188788648880678888530486888830628888088253064718812888712888125888588417888718812888671884818878488061788818868830671482388848388142882305888838843883288871482984881482388848388671881288878188017688638987868818853026784887886188826888026888830267848188784886188826888026888870945238882388823518917989588537888378880945231898309882310989830988532109890918921098909832109688909189210989098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095680.mids PN4.CrossLeaf.Archive.CrossStrict5095680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095680.numeric) 49 207) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5095936.mids PN4.CrossLeaf.Archive.CrossStrict5095936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5095936.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096192.mids PN4.CrossLeaf.Archive.CrossStrict5096192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096192.numeric) 0 247)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1681 185)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 750 32)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11450
namespace PN4.BankArchive.Chunk11451
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12440517; DFS class starts [5096439, 1060682, 63246]; lengths [108, 48, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,1280),(10240,12288),(8192,10240),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771282655318002390085356118596130791014894792150842441822388224
private noncomputable def shape : Shape := (BankGlue.unpackShape 311 0x17092945885388388042563481098848188963418817909879801998956348889634828808892563109487929840980979801991488896317909482987909488019917988956320784887880788802788889632074884819978807888027888892453689836088985360148888968936079188896088945838853608888360288888709458298295880945288238885236898368882361899836888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096192.mids PN4.CrossLeaf.Archive.CrossStrict5096192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096192.numeric) 247 9) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096448.mids PN4.CrossLeaf.Archive.CrossStrict5096448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096448.numeric) 0 99))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1866 48)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11451
namespace PN4.BankArchive.Chunk11452
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12440828; DFS class starts [5096547, 1060730, 63246]; lengths [51, 36, 0]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(1280,2560),(10240,12288),(8192,10240),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850566863304560060974550565294304950827226175752062617272320
private noncomputable def shape : Shape := (BankGlue.unpackShape 173 0x10674295838929357908879088942953048889306888929530678298298688930672982987829868897942958389295368993608899672948829458835889742982982948588096748358893458858298974884835889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096448.mids PN4.CrossLeaf.Archive.CrossStrict5096448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096448.numeric) 99 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1914 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11452
namespace PN4.BankArchive.Chunk11453
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12441001; DFS class starts [5096598, 1060766, 63246]; lengths [668, 203, 15]. -/
def input : Box := [(0,2048),(0,2560),(0,2048),(0,2560),(10240,12288),(10240,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763025726946248002109610093514679787418646495315709935616
private noncomputable def shape : Shape := (BankGlue.unpackShape 1771 0x3716024579341886188901998793168980885793610929809488901991689879310968965889019918845793288879388579320648886880688802688887932088808824537908883798853790618898790883790689884538885378088838809294588588609425388858852317989837888238838809429852982986104253471688861088818876102888098109886102588828809810288809801748689486298897188168883176480884886480884808867848588788107868878870986885372486886884688260888688076886488878837268882648886880786887882537610425798858825a79a579a798425888253798838858809458853288828810942982980948588610425a38854838885a2a3a088425388858825a3a853a8388094528885321a90982883288810425689858825a6a956a9689425888253689838858809458853288838801764298295889642958852930a892938942985298298971648329894886389816429832989483298963488938931765048288288088509809865042882388824888028885048288488088675098850948809875098850988107654888965482988548887688658880967888537206418915889481996481884880618919961888260415889512308888912889418815885880418915889481886014889188018918807261488919968862418915889189214889872688826188868837206588868806888260548885880588860588808807268882658886887826888245307688648188878688078883076886887880788853076124888483881298861248538884884835888124888488761888618818807168881688688788307618818861588818876886880781888453027888883028888530276886488878688278880278888302788880880942531098983189853098830988532109688909189210989098231098918930988102456314879848810988963179881889563179094829879094881097980989631795098879588109809894563288896388956327088048880788807828889632788807888924536088983689853607918889608893601888968945388853608888368880945238882388852361899836888238838810762945885379893899629453078889308895307688629887889307868889429538982953608899368997629358892986293485889293488909763485889358896345885298893485889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096448.mids PN4.CrossLeaf.Archive.CrossStrict5096448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096448.numeric) 150 106) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096704.mids PN4.CrossLeaf.Archive.CrossStrict5096704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096704.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5096960.mids PN4.CrossLeaf.Archive.CrossStrict5096960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5096960.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097216.mids PN4.CrossLeaf.Archive.CrossStrict5097216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097216.numeric) 0 50))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00517.records PN4.Certificate.Domain.DomainBlock00517.all_ok 1950 98) (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 0 105))
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block61 PN4.Local.CapBoxData.ok61 782 15)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11453
namespace PN4.BankArchive.Chunk11454
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12442772; DFS class starts [5097266, 1060969, 63261]; lengths [326, 63, 0]. -/
def input : Box := [(0,2048),(0,2560),(2048,4096),(0,2560),(10240,12288),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733790894748420433612370618302328524863472821878784
private noncomputable def shape : Shape := (BankGlue.unpackShape 777 0x536071245798793885792318888792318888458858892145324868882883264888820888523016889186880678888318098088231067888809688061898688318098018989145885218882188891274588583884583885302888830218888874884858872458858848824583885309883098845885880721991992145863889563288896230888899148588927148588488145885884588588178488784880672145885889148892145838853028888302888891485889721991992145885889148896721881882148848818827188188188376021457988579328887938891485889215488488548848815885880219919921488488188602145236788808838823788885231068880978807868883180980882378188078883188891458852188828892145388853028888388453888530988388148588548880214568985623888962889914858892145885884858818488076215488488915889219919962145388853028888388914858892148588914889762188821888621358883588818821888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097216.mids PN4.CrossLeaf.Archive.CrossStrict5097216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097216.numeric) 50 206) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097472.mids PN4.CrossLeaf.Archive.CrossStrict5097472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097472.numeric) 0 120))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 105 63)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11454
namespace PN4.BankArchive.Chunk11455
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 12443549; DFS class starts [5097592, 1061032, 63261]; lengths [350, 12, 0]. -/
def input : Box := [(2048,4096),(0,2560),(0,4096),(0,2560),(8192,12288),(8192,12288),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850763022733790894051522146158288645091558396980254497327104
private noncomputable def shape : Shape := (BankGlue.unpackShape 723 0x245360714828848814825888485887188128880174884828878488781880617887881788861888307612488848812988614288238884828814828848867188128887188188071688861881887868853067124588358884838843288832888124538838835068880688858845885388388452883288832588588288172948824588583884858874829845882388867128838812348888328881729828878288016729829878298678389788618818830761243885388858823488858812982986124358883507888088588458853888324588588485882488812438853888485883428858858867128838812358888328881782887880176886298298678878817886885436012788878288188012887881880618818868830612748848878872882488827188188188612882882188806782882886884306718812882887188188678188788067887886883067218818821588358881887218882188862788188278880768862888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097472.mids PN4.CrossLeaf.Archive.CrossStrict5097472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097472.numeric) 120 136) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict5097728.mids PN4.CrossLeaf.Archive.CrossStrict5097728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict5097728.numeric) 0 214))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00518.records PN4.Certificate.Domain.DomainBlock00518.all_ok 168 12)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk11455
