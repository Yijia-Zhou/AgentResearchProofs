import CrossFrames2953216
import CrossFrames2955264
import CrossFrames2957312
import CrossFrames2959360
import CrossFrames2961408
import DomainBlock00269
import DomainBlock00270
import DomainBlock00271
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData033
namespace PN4.BankArchive.Chunk6432
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7081995; DFS class starts [2953389, 552930, 34728]; lengths [309, 143, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038521667023419456920230092461299674458461342552064
private noncomputable def shape : Shape := (BankGlue.unpackShape 903 0x674052917969869829179693896985291697938969798291697938969793895029179882916979869829017988169798698429051638930889683891638930828896838951638937488428889638937889613893891374288842888932889295016838968861881438983890168389688618814389838974029517389308897808817389038932889739908288295713893991360880828893268889713588938913645888028842888932688890295718813898718813893895297138981348893892971389814368893894389840295107389238987326888936288288923086889389102738968389378897362882889623893892348893892038936889083892951637028842888240858858808488973025888258488588932058488458138985880588584889362780880882708808588788916734208588088208889324058858808804884588897032458884889342588588258889023458858893488932451389813898588415888588936274880880882708488084887808892905173088936889738938913678870880889267887880868851463788973893288963893896348894328898146738932889730889328896389738938964389847389389788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953216.mids PN4.CrossLeaf.Archive.CrossStrict2953216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953216.numeric) 173 83) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953472.mids PN4.CrossLeaf.Archive.CrossStrict2953472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953472.numeric) 0 226))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00269.records PN4.Certificate.Domain.DomainBlock00269.all_ok 2018 30) (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 0 113))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6432
namespace PN4.BankArchive.Chunk6433
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7082898; DFS class starts [2953698, 553073, 34728]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-4096,0),(12288,16384),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887612152341038521667023432749403012037656545416757541542580224
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 113 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6433
namespace PN4.BankArchive.Chunk6434
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7082900; DFS class starts [2953698, 553074, 34728]; lengths [479, 261, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,8192),(5120,10240),(-8192,0),(8192,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488899558712873338187655410849836930408405716952135254016
private noncomputable def shape : Shape := (BankGlue.unpackShape 1479 0x294517360294578818857887188842957188871688688188529718818829716986881880294578871888578871888529471888718882947130889082881887130889083891389088932964095878909587890458858854884788728889736429095189178890929517889176888929094518917889517889170928889936294095880958189290945885878891736029451881885718881098098294576188188188618817088878857168088680881698698761881083890886198188029457188808188570818808808718882945710832889082389810838908288701389288136889238980188132889288570188132889238980188138928870138928831268882688890188132889238989362909457188976989571889769890294588588294571888710888857082888708188897360929451788916878895176888917688890929451709288891709288098951709288098917092688809288996329094581895189189929093451891895189178899571365402973898297389829038973898042971888297188389429716983891869829718880294571888708885768887688688529473898738982947018813896886389389763893896889364092951788917389890929517889178890929541788937889417389288917389899136294095878959098290458858789548847688978993296409578971999509789097894095871899095878991736029547188198178978841789098178978829547168389690881698698713896981389847136889680886188188713896886838902954078871888708188088407887389807887882954701389831288890389318897310888932889470318893128828890389318897310828808893188993629509471899789094769897892904578978957897895472888728884708288873898973629095417698698917889417688891788909295417092882889170988941709288098917092888993296509418978909418980954718987884718987889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953472.mids PN4.CrossLeaf.Archive.CrossStrict2953472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953472.numeric) 226 30) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953728.mids PN4.CrossLeaf.Archive.CrossStrict2953728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953728.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953984.mids PN4.CrossLeaf.Archive.CrossStrict2953984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953984.numeric) 0 193)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 114 261)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6434
namespace PN4.BankArchive.Chunk6435
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7084380; DFS class starts [2954177, 553335, 34728]; lengths [615, 298, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(8192,12288),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422096580700251205790447918571899357779402008501673401536512
private noncomputable def shape : Shape := (BankGlue.unpackShape 1825 0x4297136529407168868818871586985869815888071389389188715868869818804297613898135889389169389693892976199158088358896915883894296719997153893480889358488915838935889297619915389308298953893089969158389583895294071588588188751881389389581880758188588751881389389581880294715308893086889538902882688389153890838958208887153088930868895308890389368895138928813088908288429751348688934868891436288288936082880828893468862882889513488932889136488488936488288929751360880889362882889136028828488028824884889360288248880288248848895138932889136088088936288288996354290178881769888290176988698176988688429016873898687881678973588938968738982901678973893896878816789735889389687389893542901788788175838987389829017389873898715838938915888290417258083893892580888723898288173582088892358893897328893894175348893648848288953893682889736858893688917536889362088820880889536889362882889736288288936889913652940789789087892940718897691389890769188976918995294087880878829047158828887582888475188128832889581997518813892888963295408808789401887198907198971889935294087880878829047188871288884715838938919871583893891989297316540297188829715886981880297389829718884290761991389389691887619913584889583896915883890297693896982976941888694885429075838987581389858802975888297588840297513893893108688082889538931088288929753148868893146088088688642888428889531889314688868488902975188341888913894882974538931889358894583898650294178869817887884291788688297188842901687389868788167897389389687880291769869868829176888687885429071389818871583893891880297389389297188842901732588893288973288938917536889632889328895389368897368288936889290713893891389871458688688368891438983899136504298298429829840297892976989029789298542908802982984290738987583898029718892978893602954789847188971889542982984297188929789529048847888294071888713893898071888718889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2953984.mids PN4.CrossLeaf.Archive.CrossStrict2953984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2953984.numeric) 193 63) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2954240.mids PN4.CrossLeaf.Archive.CrossStrict2954240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2954240.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2954496.mids PN4.CrossLeaf.Archive.CrossStrict2954496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2954496.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2954752.mids PN4.CrossLeaf.Archive.CrossStrict2954752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2954752.numeric) 0 40))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 375 298)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6435
namespace PN4.BankArchive.Chunk6436
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7086207; DFS class starts [2954792, 553633, 34728]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905544932235993232826940750229674101745017824007442432
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 673 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6436
namespace PN4.BankArchive.Chunk6437
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7086210; DFS class starts [2954792, 553634, 34728]; lengths [214, 147, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378632101503086217263191679393574003936184529707501074627186688
private noncomputable def shape : Shape := (BankGlue.unpackShape 721 0x1304295671389389188710389483890389348891083890838967148848819871038948389048848389108488083892956713893899710389328890389328891083890838967138939997130288258889038932889130829890838945296173499997389971340828802885288288934082880288288913408808299934808892967148389389139938971430858993058956889934082880288682889143088930859993408808895296713993891987130528828859692899302588588528868288913290899325980999296713589939919871305488692986589542898489930258859869258999135096990989302886928899329045167887389389687881678870838938968728885167897308893896973898167987028832889208886799723898845167389873482889348896788738938961739987981734288288934889732889389561738987881732588088932889738938961799917320980889328897328893899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2954752.mids PN4.CrossLeaf.Archive.CrossStrict2954752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2954752.numeric) 40 214)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 674 147)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6437
namespace PN4.BankArchive.Chunk6438
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7086934; DFS class starts [2955006, 553781, 34728]; lengths [217, 66, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(5120,7680),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710889406948749939988632720624467413323776
private noncomputable def shape : Shape := (BankGlue.unpackShape 565 0x2945710362882488893642882588825848848588902638938968862438938934889234858893488910326888936288258889026888263893488963893897013628824888962389823488938916342882589893245895088948589962438935899483892345895899348891036828896348288932488488906288238986248389389234889389570132658858868892368588936889136258488584882548840888584889362584885882584885889013268889236889389132658858868892635889358893688970316258882588826588588688913625488488548848825408788087884087880878854884889632548848858893254188841880884588890132688892368893891362588825878858896235889389235889389)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2954752.mids PN4.CrossLeaf.Archive.CrossStrict2954752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2954752.numeric) 254 2) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955008.mids PN4.CrossLeaf.Archive.CrossStrict2955008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955008.numeric) 0 215))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 821 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6438
namespace PN4.BankArchive.Chunk6439
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7087500; DFS class starts [2955223, 553847, 34728]; lengths [474, 131, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-8192,-6144),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458787381784722816232556074837610336780103299651584
private noncomputable def shape : Shape := (BankGlue.unpackShape 1209 0x529716034258858852882688688943528826886889352687886878826874818818867887188188953402882880288258788587889034288270848588088708889432487884871888932745868850818806886188188548088418808688710488485868804884858288108584880858488963402588852882688802586885885218882681788816878889025438938943893178878894358895389318895432889321588818894321488818893217458858688485808873893891708485880887889160342882588893458288528827887889503288934828890324884889432889327584888718889634208808802588852882889025389348893488935482884288271888788929761034258958925687889568899435268868899352687480884886788708481881889904325895899325681889589934256889568892568178878895681788899103425488958925076888768483896889508718889943254876886889547887081881889932574608808188601881389389013893891389358896408808188408188018818389957014868848288416886838816288238886388238880168828814688682884688682889902435188993517086888788994358993510888994325148788487889514878889932517648083894088038938964838948083897368893899517028843883288288083828870838808899610342882589589943258958993257889578899340288258958902589825788958991034258958925788975898934257889578892576488480888975018816886889589902345895788993487889342578897589825716888897518895899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955008.mids PN4.CrossLeaf.Archive.CrossStrict2955008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955008.numeric) 215 41) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955264.mids PN4.CrossLeaf.Archive.CrossStrict2955264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955264.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955520.mids PN4.CrossLeaf.Archive.CrossStrict2955520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955520.numeric) 0 177)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 887 131)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6439
namespace PN4.BankArchive.Chunk6440
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7088710; DFS class starts [2955697, 553978, 34728]; lengths [457, 59, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-6144,-4096),(12288,14336),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194016407029602220633917825983356673586120718037089343526912
private noncomputable def shape : Shape := (BankGlue.unpackShape 1031 0x29713605248848824687886878846878878852468788687884768887688824678870818818867897081588858846718887018815883880818867897108588088081885024788788478878824587088858708884758188588758088802470389538931889085838970389358688908588470818808870818808824750188168868806188318896138934889138934889508188061883896188138938975038961883890368188963188931488488950838903688963893188947015832888582885126888268881623888328828826388388688015888518812688826888705188132888288513882881362882886828826838868805818851881368882688896032548846818868188548841881889352468188681884188188246188173898788681788788416870888688168788890325418818841708588878817088878854884178881889532415878858788158788588417888178889324175083896083890298389508806886838973688936889175086886083890838950886389083897368893894170288538823888082588872388828817028852882388808258887388891365028827897890248848827469889746988850288274888788027488874888274580885808848874085818808588488963025848858852788827488874889902358478889358488953274888748889237415868881588848893741881884889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955520.mids PN4.CrossLeaf.Archive.CrossStrict2955520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955520.numeric) 177 79) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2955776.mids PN4.CrossLeaf.Archive.CrossStrict2955776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2955776.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956032.mids PN4.CrossLeaf.Archive.CrossStrict2956032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956032.numeric) 0 122)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1018 59)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6440
namespace PN4.BankArchive.Chunk6441
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7089742; DFS class starts [2956154, 554037, 34728]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(5120,7680),(-6144,-4096),(14336,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212569451988407661476870883975974684492970139528894371840
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1077 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6441
namespace PN4.BankArchive.Chunk6442
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7089745; DFS class starts [2956154, 554038, 34728]; lengths [170, 28, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(-2368,-1184),(0,1184)]
private def inputKey : Nat := 31040410952045855799018868222630921260700154200602827939706951381154204243968
private noncomputable def shape : Shape := (BankGlue.unpackShape 395 0x13025468708886870888468708886970888546808788680878846808788680878852647887894701881389389081887038913896881389846718887018814883880818867887018813883880818864278878827887892470589568188908589731589893188947018815893880818870188138858908139889032546818868188468188681885418818841881889325641888417389878817389878864188941708389873898173898788546189170888788169708886884618817083888788618817088889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956032.mids PN4.CrossLeaf.Archive.CrossStrict2956032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956032.numeric) 122 134) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956288.mids PN4.CrossLeaf.Archive.CrossStrict2956288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956288.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1078 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6442
namespace PN4.BankArchive.Chunk6443
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7090140; DFS class starts [2956324, 554066, 34728]; lengths [754, 241, 1]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932580074399908938816520311807027954754421123337266122255783936
private noncomputable def shape : Shape := (BankGlue.unpackShape 1991 0x01325407368893897361881829893681889073688938973618818893681889407368893897631889315892989638931889073688938973618815892989368188954078871388288188078871388288288407887168828818807887136888288188932541078876829868870829881078876888708298841078876829868808768881078876829868870868884510878881087888510878881087888913254760314884889134688588934588586889031458858829488931458298529829087884529829852982918890613892983158829896134889348891358488934588587889703614882981548848829588963145885884586885889315429829842908788290884529829188529829890361881588298963148848893145885884588588947603158954889951348688943893688990315488952989931542982908788954291882910888996031889513893899031589589931548895487889976031589589931546886889546888990315488952989931542908788290889542918829899603188931589589903158958993154889547888995470162388832488828826838868816234858848834884883245885808788458858824588588485886234858848834888234588588458858834884880126886882688816234888388235885883588862388388234885883887013268588688682882683886881632584885882488488325488408a08854884882548848858488623488488348882354884884588588358858801328828826888136288275888788628825888263883788788683884071632888325898288628823888163883886828876135248848895288923548895893589813245895087889458958925488954889234589518895488934858958961523888923883881325894882589823488589388701632888325898288623888238886135248889528892538895388913254087880889548892548895488923548895488935895890136886886828861352889589258981325897882589823589589388932541760329893482989029389329481889603893488902983298973608808298936808891760329893298902938932914888960838902983298976308893082989368894176032989354889902938932954889960389358990298329589976308893082989638930889176029835298990293893295188996083890298329897630889308298963893088954170268882638834884883688688028826838838870838288083881702688826388318883688688028826838838870838288083884170268886328828823589589388026888638823888702883688288083881702688862388823589589388028862882388870838688083889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956288.mids PN4.CrossLeaf.Archive.CrossStrict2956288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956288.numeric) 36 220) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956544.mids PN4.CrossLeaf.Archive.CrossStrict2956544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956544.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2956800.mids PN4.CrossLeaf.Archive.CrossStrict2956800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2956800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957056.mids PN4.CrossLeaf.Archive.CrossStrict2957056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957056.numeric) 0 22))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1106 241)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block33 PN4.Local.CapBoxData.ok33 936 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6443
namespace PN4.BankArchive.Chunk6444
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7092131; DFS class starts [2957078, 554307, 34729]; lengths [174, 29, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(-2368,0),(1184,2368)]
private def inputKey : Nat := 33132389797807386100570086337734270692719588470357446890388290389710389401600
private noncomputable def shape : Shape := (BankGlue.unpackShape 405 0x613025488748885488748895276848987469869897268488469869928890325488488548889325746888876848885748887488891302574088088874086880868848875488488588275460818803897188903688967883894608188038913897886083890389318895488488754018816828868802881738882884018861881788801886188138884598588902357418888741888893745885885889327541680838938916808868841680838968816808868854188941888754108288810888410868881088854884889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957056.mids PN4.CrossLeaf.Archive.CrossStrict2957056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957056.numeric) 22 174)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1347 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6444
namespace PN4.BankArchive.Chunk6445
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7092536; DFS class starts [2957252, 554336, 34729]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(7680,10240),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710902699431531885183878462934542863847424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1376 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6445
namespace PN4.BankArchive.Chunk6446
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7092537; DFS class starts [2957252, 554337, 34729]; lengths [391, 98, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458833053710902699228707789147362479282005846544384
private noncomputable def shape : Shape := (BankGlue.unpackShape 977 0x32904517026888263893488936889206886389389083897208389083892083898170268389688623488938923488938902688862389823898720688638938908389268088088517026389389389263588935889368890238982638938938972308688938923088938917026389389688263588934588588963893890268882638938968872068836889083892083890884517634258808825808808588932458088508808178884088085889632480884889324088085880848897362488824808848893628824888917632408589058951889048848158989324018815898015898157389895890481884188158989632408808808488932048188418815898084818897362480880882048848188088936288208889517632508488048814888058858148889320548841881885418818814389738984880581885488148889632508808808588932058488581488808581889736208588820588581880889362882088891763205148884881546888469885848801588815488488588902314578878858788458858893148889321543788973893894376888973893895438938943893891457887885788788458858896320588548848808158889230158848815748887488858890318893158788897362081880882014888148880818893620888208188899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957056.mids PN4.CrossLeaf.Archive.CrossStrict2957056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957056.numeric) 196 60) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957312.mids PN4.CrossLeaf.Archive.CrossStrict2957312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957312.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957568.mids PN4.CrossLeaf.Archive.CrossStrict2957568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957568.numeric) 0 75)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1377 98)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6446
namespace PN4.BankArchive.Chunk6447
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7093514; DFS class starts [2957643, 554435, 34729]; lengths [171, 161, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439235203939316423962055718262113513174085892385518186997501952
private noncomputable def shape : Shape := (BankGlue.unpackShape 663 0x613290457691889769198957691899769995476913298999769193999469713489938997691399389993294051789817898517698978976913898905176989871698895769188976913898991302945710288268882086880881929871038963893896083890828816989570238982318891882987013892881368896298288269982945716324890889532889038934899632488893258489088919699761034889348289930288488910328893428828893028842882889691938957136599508809996325898925389309990859389976130289993270989099913028872489498990238938932759999969139999329045172083898872888176288288972888571208389823898188712086880882389819945713628824888936889138938971632889320888963893891693896885716328993208889368891997163288932088896389328891999)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957568.mids PN4.CrossLeaf.Archive.CrossStrict2957568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957568.numeric) 75 171)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1475 161)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6447
namespace PN4.BankArchive.Chunk6448
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7094178; DFS class starts [2957814, 554596, 34729]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(5120,10240),(-4096,0),(12288,16384),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731422488905545023581239362583281301906322128904747075097350144
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1636 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6448
namespace PN4.BankArchive.Chunk6449
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7094181; DFS class starts [2957814, 554597, 34729]; lengths [128, 76, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378632101503086308608437809149914555612832556867230325717094400
private noncomputable def shape : Shape := (BankGlue.unpackShape 407 0x13452906713998971308488930828891329893896713993891987134509908858893458288588913459889348890296791997130858893082889310882889296719997134508895889342695890982889314984989052976188138948869188297691348893896931889295671888741389389188418886748897413893893894389893429051697389389687881679972389828868738985617888173288938973898617898173248889328897389389295016878868861788817488878801687886878861881748887889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957568.mids PN4.CrossLeaf.Archive.CrossStrict2957568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957568.numeric) 246 10) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957824.mids PN4.CrossLeaf.Archive.CrossStrict2957824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957824.numeric) 0 118))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1637 76)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6449
namespace PN4.BankArchive.Chunk6450
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7094590; DFS class starts [2957942, 554673, 34729]; lengths [812, 67, 0]. -/
def input : Box := [(4096,8192),(0,2560),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458924398957019163289301616636659880353718637449216
private noncomputable def shape : Shape := (BankGlue.unpackShape 1757 0x40295731026858868865488248885288248848802688862488488258488588931028825868858820868588086889731062588824888624588588458882458088588458880268488688624588848824588588488931026888624888248880268886248882488895297316450288278878802688788268748886788714888850880288287885402882788758880288288402708389088708188827453893688958389458389588750841888013888413882881885488408188802882748887458888645208808802688826818816888528820880884502882788788021788788188217458688845888738981708458882887885208808802882788788931465288028872888508288028827488878865878858208886452882088088582884528820878908788582889297613402568788687885687886878852687418884886789714088881882687438984886789714088848818805288288526886882688687889340256818868858825681788868178885168788868178882058858805885889314025703893468889083897038936848890836889570813888088078871388818825746310880889301881588588963893188946318893081889683897643108588088931889430188158858893188964318893894308188938957013468884884268888143628828868288368868846288238886880138848841368868868813888701368488688648848864135888388138884135288858823883881388388013688868846138881388288618818802578874888578878852476888874138888438882476838987887461880818884688840251708688878817086888788518817888251764088840838984680888764884389868488176408884083898648840888764884083898684885170288648842888084288870868881706886488428880868870868880251887885882541788884718888517888178889631402588588572889728880288588420588588085882588088931402758887588827543898684885987540878880846888588027888275888758884025885882751881885887518818882087880878892905731408588688468088893412882888973146088082886886428884082888931468886848895743165885828865885828893618818894316858868893688974631508808828893102885288288208808893618818894361881288288936889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2957824.mids PN4.CrossLeaf.Archive.CrossStrict2957824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2957824.numeric) 118 138) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958080.mids PN4.CrossLeaf.Archive.CrossStrict2958080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958080.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958336.mids PN4.CrossLeaf.Archive.CrossStrict2958336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958336.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958592.mids PN4.CrossLeaf.Archive.CrossStrict2958592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958592.numeric) 0 162))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1713 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6450
namespace PN4.BankArchive.Chunk6451
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7096347; DFS class starts [2958754, 554740, 34729]; lengths [205, 56, 0]. -/
def input : Box := [(4096,8192),(2560,5120),(4096,8192),(5120,7680),(-4096,0),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458924398957019163289301616636660600940654133006336
private noncomputable def shape : Shape := (BankGlue.unpackShape 521 0x29405170238982638935889368892308688908389732688892389817026838968862348893892348893892608389083890868872638908389083892389851763245808858840858889324508808178885808805884581888963245888488932458088840888973624888208488088936828891763240588588088048841888923405188188157389876888588058858890341888934158881889632408884889234081788808893084889763208889320848808896328893208889051763892488824888738938917624888238938926886887268882885714638932889688638943898146389389688684887164328898432088893896389438981463892389868868288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958592.mids PN4.CrossLeaf.Archive.CrossStrict2958592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958592.numeric) 162 94) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958848.mids PN4.CrossLeaf.Archive.CrossStrict2958848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958848.numeric) 0 111))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1780 56)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6451
namespace PN4.BankArchive.Chunk6452
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7096868; DFS class starts [2958959, 554796, 34729]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(7680,10240),(-4096,0),(12288,16384),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532194212566458924398957032455772083561831906343239734333034496
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1836 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6452
namespace PN4.BankArchive.Chunk6453
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7096869; DFS class starts [2958959, 554797, 34729]; lengths [100, 81, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-4096,0),(12288,16384),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439235203939316515307301848018454064850733919545247438087409664
private noncomputable def shape : Shape := (BankGlue.unpackShape 361 0x6314502976919892976919990297693199992976939990529769892976989529789297699929450718897691889071889769198905718897895769897899314290573218818898731268882688893995736148848841588288188938976314789849893147088984288896389389290573898734188898574389887436889882940571238988871268882881885716389238938938918871623998243898389638923898169990571888718885714888871488889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958848.mids PN4.CrossLeaf.Archive.CrossStrict2958848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958848.numeric) 111 100)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1837 81)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6453
namespace PN4.BankArchive.Chunk6454
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7097232; DFS class starts [2959059, 554878, 34729]; lengths [374, 191, 0]. -/
def input : Box := [(0,4096),(0,5120),(0,8192),(5120,10240),(-8192,0),(8192,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374461797442540160704432639138626318258751780804353867776
private noncomputable def shape : Shape := (BankGlue.unpackShape 1129 0x2945613702954688688461888618885294688688294613898188613898188029456188861888568861888529461888618882946130889389188613088908389188937092954884189189092954189618984168896189891372909458858829054884885488468868893729094882909458858896317029546188863898460888688295463179889318896378188931889467389318893798967389308893798902954618886083898460838908860838908829456310828808288931889603188931788288931088088956310828808288931088896031889317882788893081889097294516889167888951688916788892945160928889160928809895160928889160923898098993170929456896895689689029548848829456389863188985638986308898709294588588092945868856886889561730429586882958845296882967918885298296889302945688688586885429618882968829461389088188637889897309542982982946886889309295468868846189861898913709429588298290488584889370929588092958488963170295468884389842956783893897389360888929567888783890295460888638984608389863898294563018817887889308188963018817887889308188956378088930889637088088930889709294561898167888956788878189092945610928891891609238980989561788918916093898993170929458689588029548848829546389868846389863898709294588588092954688846886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2958848.mids PN4.CrossLeaf.Archive.CrossStrict2958848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2958848.numeric) 211 45) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959104.mids PN4.CrossLeaf.Archive.CrossStrict2959104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959104.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959360.mids PN4.CrossLeaf.Archive.CrossStrict2959360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959360.numeric) 0 73)))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00270.records PN4.Certificate.Domain.DomainBlock00270.all_ok 1918 130) (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 0 61))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6454
namespace PN4.BankArchive.Chunk6455
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7098362; DFS class starts [2959433, 555069, 34729]; lengths [479, 230, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,8192),(5120,10240),(-8192,0),(8192,12288),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194735982142938980872612964695800188147167252354565525620150272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1417 0x2946173540296188829678882906188867888402967199138958879188296748851881488488781882906739913893897918867951881389389795818893542906188865818880296581888296581838958840296135874880889538932788891358788935889296517838974884881743893893482889748389438932889513897881378488974884838902961358078878895389038973892881358088958083892965173893893782889173028848893028828897320880889320848808895138938913780889738932889973542906886188829061888618884290617988188617838978818829061788818861793588978389179389788935429061888615888188290613898861583893891882904162580838938928862389886132588893288912588828846153788937488288937858891538973892883896153788937288208889375882889153893788932889913754029829802982984290868929068968954290882908829046188861888465813898865813897888973429580885290882908689935294088088290468868846188861588889673154290688679880296882961888402967831889793892967399538931889795838902967938982967399348897938950429688298429618882968804296178888296788842967815838987918829678188798931540296581888296583898029688296588840296135878088973588958083891358895838929657138938913893897314088808893140888084889513893893178878890296358788938929645389378893588954883488950294618886884296318893892963898029461708838938910888617887881884296153788973088932889358788915389378893892961458788838915888973154082980829840298296890298298052982948852948829468989315429088290884029638982965838982908658885290488488290468884618886889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959360.mids PN4.CrossLeaf.Archive.CrossStrict2959360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959360.numeric) 73 183) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959616.mids PN4.CrossLeaf.Archive.CrossStrict2959616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959616.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959872.mids PN4.CrossLeaf.Archive.CrossStrict2959872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959872.numeric) 0 40)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 61 230)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6455
namespace PN4.BankArchive.Chunk6456
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7099781; DFS class starts [2959912, 555299, 34729]; lengths [0, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(0,4096),(5120,10240),(-8192,-4096),(12288,16384),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194736374467783661902815749604169039019061952091081676226056192
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 291 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6456
namespace PN4.BankArchive.Chunk6457
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7099784; DFS class starts [2959912, 555300, 34729]; lengths [163, 127, 0]. -/
def input : Box := [(4096,8192),(0,5120),(4096,8192),(5120,10240),(-8192,-4096),(12288,16384),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841945987065324946930014196170802292725572380053564926845800448
private noncomputable def shape : Shape := (BankGlue.unpackShape 579 0x310294567399314808828897389318897699631084880828993108989567319893108288082889739931889769963108288082889310880889429576194991986134858289943288935828891348894838976194891886143288937909299942389389327909909891348298943893892957639996315084890288794995248908802989931580895828997639939963105792997928979549949802588588792488488931079298794980288489929045617923898798179881678208887828867888516780828879088678288817638986082389808867828878845671891348288938978138987614888816438923893894828863892885617932580880889793288979132889389761399299916230849990389389239908862389389238989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959872.mids PN4.CrossLeaf.Archive.CrossStrict2959872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959872.numeric) 40 163)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 292 127)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6457
namespace PN4.BankArchive.Chunk6458
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7100366; DFS class starts [2960075, 555427, 34729]; lengths [201, 19, 0]. -/
def input : Box := [(4096,6144),(0,2560),(4096,8192),(5120,7680),(-8192,-4096),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578197887122147795562894334682557893656393522630656
private noncomputable def shape : Shape := (BankGlue.unpackShape 439 0x2945631072882488874288258882485884858802788827488485887848893170848808582882780880878896031728824888728824888973142882589824858948893142589825688958924858948893170848802884828870828808248889563107288258887258488588254884688688584880278588788725848858825848858893102788872882588802882785887889603172882588872882488893172548848854884882540868808688408688083895488488725488488588245088088508808848893017828827888172688826488868872488826488889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2959872.mids PN4.CrossLeaf.Archive.CrossStrict2959872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2959872.numeric) 203 53) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960128.mids PN4.CrossLeaf.Archive.CrossStrict2960128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960128.numeric) 0 148))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 419 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6458
namespace PN4.BankArchive.Chunk6459
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7100806; DFS class starts [2960276, 555446, 34729]; lengths [400, 101, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-8192,-6144),(12288,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155347578152215195981204846700469531535509812029408958464
private noncomputable def shape : Shape := (BankGlue.unpackShape 1001 0x52967134528820880885208808802788688278688786488894532889320880889532088088932068878618880878188913452088088026888264888648885026888265888658880260848588088608188826478588578870880818854884878088641788588158087885808788458815888945320888932086188808188950328893261888688902361888931889236145885878878488158488893162485888868897134582885288208808894328895389328891354288082884208880288265888688954389328894328890328893268889296713402589825895890257868895798925796488895786481888994320589785890878589903257889589932758956188897589516888991340256889589254867888954867888902560389784838908788956081880889256740880389318894081880318893185889748083894088038931889956074818814884884718818871388288132882882388874808188018841881388899034256889589251608886889518899432514868868895168889932516478088708389083897488480886748389483897848895160288478878288278886238888997134208808802882679886788894320888932086788808688931402882658986589802658986589826578480889589657808895894208589085890265898589265188958956188899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960128.mids PN4.CrossLeaf.Archive.CrossStrict2960128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960128.numeric) 148 108) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960384.mids PN4.CrossLeaf.Archive.CrossStrict2960384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960384.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960640.mids PN4.CrossLeaf.Archive.CrossStrict2960640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960640.numeric) 0 36)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 438 101)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6459
namespace PN4.BankArchive.Chunk6460
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7101808; DFS class starts [2960676, 555547, 34729]; lengths [409, 56, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,8192),(5120,7680),(-6144,-4096),(12288,14336),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763850959188148967054045176214597501068280045891069015452833792
private noncomputable def shape : Shape := (BankGlue.unpackShape 929 0x29671350248848824788788468868802478688786884678886882478658389878658389847699615808858818876896018815888188903524888246887868848895324688846888932476886188878618884167988688168889135024688688468868824658788865878884658188865818880246038935878890838960389358788908389460813888088608138880882465738903891887038931889031889314884889578088708389038931889657083890389389703893188903188931488488957808803788973893188946015388328885827888517838878817328883288288728824888150880878388580878860153883788858288517838878817328883288288728823888058188518813788828890325468868846108588818861085888188548841688818895324615888865818884618886188893246157808870838902983298957887389389158780885878861578088708389083895788780881580878858788416028852882788825888623888816028858278880858860828889137502886288802688862488488288502882688688026488864888264587885808848864581885808889753208808893028826488848895023898236889389032648888932641881888648889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960640.mids PN4.CrossLeaf.Archive.CrossStrict2960640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960640.numeric) 36 220) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960896.mids PN4.CrossLeaf.Archive.CrossStrict2960896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960896.numeric) 0 189))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 539 56)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6460
namespace PN4.BankArchive.Chunk6461
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7102738; DFS class starts [2961085, 555603, 34729]; lengths [0, 1, 0]. -/
def input : Box := [(6144,8192),(0,2560),(4096,6144),(5120,7680),(-6144,-4096),(14336,16384),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763851155350571353241072735259498120369378418143171455003678720
private noncomputable def shape : Shape := (BankGlue.unpackShape 1 0x9)
private noncomputable def strictPart : Key.Checked := Key.empty
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 595 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6461
namespace PN4.BankArchive.Chunk6462
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7102741; DFS class starts [2961085, 555604, 34729]; lengths [155, 23, 0]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087455961649341995754671958542814747222633632124413080313550848
private noncomputable def shape : Shape := (BankGlue.unpackShape 355 0x3102547860888786088847860888786088854786887868847808688780885274699688460389318890838963087818893894769860188138828808188768960188138838808188742868926886882460389785389908389630878589938946018814882880818860388138858908188025478188781884781887818845885882457688610838938918871881608389868857816088868878160888688457189160888688781608888517868878878168889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2960896.mids PN4.CrossLeaf.Archive.CrossStrict2960896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2960896.numeric) 189 67) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961152.mids PN4.CrossLeaf.Archive.CrossStrict2961152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961152.numeric) 0 88))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 596 23)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6462
namespace PN4.BankArchive.Chunk6463
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 7103096; DFS class starts [2961240, 555627, 34729]; lengths [756, 220, 1]. -/
def input : Box := [(6144,8192),(0,2560),(6144,8192),(5120,7680),(-6144,-4096),(14336,16384),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548408545790468621233225941001335026951768085923782085310437376
private noncomputable def shape : Shape := (BankGlue.unpackShape 1953 0x03125460378893718818298903893781889603788937188129829890389378188940637889389673188931589298937818890637889389637188158989378188945608138828808188068867188188788560831288828808388068863188788388245160878298087886082988106886782987880862988516087829808788608881068867829878808688451688810868885168881086888913245670314884889314588587884588587889031458858829488931458298529829086884529829852968829188970318893148848890314882989314588588568848896703158958993154878895487889903154829892948893145298952908688945298952918899703188931488488903148848893145895894589658989567031488298931458788587885488488903154884882958893154296882984290868829088542982984291882989037188158858897315885889315864888586488896703158958993154788788954889903154298892958993154290868829088954291882989973018815895899031589298931564888956488899456013728824888782882738838878817324858848824884883245885808688458858824588588485887243883588848388243588588358858834885880137887882788817328828832588588268887248882583885886071328882388813248882882388871342882589845895892458953889483881324589508688945895892458958948589243589589358958934884880713888138828871348848823888132488488248882348848838856013728825888782882738838878817325488488588248858832546888408a088548848825488488584887235885883882354884885488488358858801378878827888137288258858872882588872388823588838806713288823888132589828823888731888138828867135248889528892358958938813254086880889548892548895488923548895488935895897132888238881326589882688823688838893245167029834298298902938932948588970834889029832989673298930829897389083891670298348589902938932948589970838902983298967038938902983298970838908389516702983298902938932958890782987389358896708389029832989078878389167029835298990293893295899708389029832989670838902983298970880838945160278882738834884887838802882783887886208388088208881602788872388823488488388028872882388860823888082885160278882738838588783880827888608238880881602788872388823883880878288608238880889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961152.mids PN4.CrossLeaf.Archive.CrossStrict2961152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961152.numeric) 88 168) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961408.mids PN4.CrossLeaf.Archive.CrossStrict2961408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961408.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961664.mids PN4.CrossLeaf.Archive.CrossStrict2961664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961664.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2961920.mids PN4.CrossLeaf.Archive.CrossStrict2961920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2961920.numeric) 0 76))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00271.records PN4.Certificate.Domain.DomainBlock00271.all_ok 619 220)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block33 PN4.Local.CapBoxData.ok33 937 1)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk6463
