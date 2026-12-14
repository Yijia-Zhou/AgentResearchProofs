import CrossFrames4038656
import CrossFrames4040704
import CrossFrames4042752
import CrossFrames4044800
import CrossFrames4046848
import CrossFrames4048896
import DomainBlock00380
import DomainBlock00381
import DomainBlock00382
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData053
namespace PN4.BankArchive.Chunk8960
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9747529; DFS class starts [4039957, 779504, 54373]; lengths [56, 69, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,-1280),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721411011215643956522037710409682330347520
private noncomputable def shape : Shape := (BankGlue.unpackShape 249 0x617504398843929839298043929839298439296188839298504298298429396882939804293968829842939618298829396188875094392968839298409392967918980939296885094293965888293984092939629189298092939642988817508488493985029829829408887539409884939098529488429098298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4039936.mids PN4.CrossLeaf.Archive.CrossStrict4039936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4039936.numeric) 21 56)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1264 69)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8960
namespace PN4.BankArchive.Chunk8961
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9747779; DFS class starts [4040013, 779573, 54373]; lengths [698, 264, 28]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-1280,0),(0,2048),(-2048,0),(0,1184),(-2368,0)]
private def inputKey : Nat := 28948400187168694500618974203922891843380681707560039303433041925168800229376
private noncomputable def shape : Shape := (BankGlue.unpackShape 1979 0x17054238798381882388388423791881798790968931868818096882381883818854237965888795188186893658188851881688678882379879188381858842379610880858918879160858996058954989936179879085891879816087958908798679058954989790825898237961888791488460889836188816884679888054236188810885809688368818688236881868838842316886097880981086788809675885887858816088860938288380982318688108809468886184883885423651881088780848858180881568860878808788560878886078874884288808782883618582885886158088582088818582882361858881658886584088858863841888388423610785887588548842988075885488488754884392988542982984293982981087858807858875885848816075885848875488418885428884218882880785887584985288428886075488428885428884208882887542388388288423798a18380882388188542a18388238884a2a1868807584985288248885742988243888488749298246a96894689863120858882058854884788808588120858488084882045888457887188688587880488478878831288208881208588820588548848808788236140878884708808588788184088816408785888408788846078875885828805885878860878808864318288128820888381883188418288875094237965818987956896109899365878098856788867098091897909823796887958468983688586488809423796109549899139098979609154929899936790951899791098967909512498899790925189918923796418988794610958899618993647918984884679091897921898679885094236578098709189091488958718909189567189091890918960971458288891425838882889091748824888936582091890985828865209882091488909488528820918909823658478189858488564189848864109788918941898635848845828883858488094236709514392988914396298839298909514293982989142939a29398971095839498909513929891392989609751423798a36885808a2387983889142a36a8a2379aa3688408a895142a6aa23aa6388894a12a6aa9095174382982982438a689468889174929824a6a946a9688963209514788891438788890914588892094517388688917368868826a8688915788768826888909745189189189415889189321095889189209154884798788970918910989236471095889091582989178894109788918946091758288528824388889091578878288961097889109588963420918918928842091588909189218983428884209189788288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4039936.mids PN4.CrossLeaf.Archive.CrossStrict4039936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4039936.numeric) 77 179) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040192.mids PN4.CrossLeaf.Archive.CrossStrict4040192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040192.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040448.mids PN4.CrossLeaf.Archive.CrossStrict4040448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040448.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040704.mids PN4.CrossLeaf.Archive.CrossStrict4040704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040704.numeric) 0 7))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1333 264)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 101 28)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8961
namespace PN4.BankArchive.Chunk8962
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9749758; DFS class starts [4040711, 779837, 54401]; lengths [92, 62, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-1280,0),(0,2048),(-2048,0),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771281674505890230787102992334534911965784849427810136851769344
private noncomputable def shape : Shape := (BankGlue.unpackShape 307 0x1507429829824388848874293882982436896581889386894638886887049298492938689204386188938689436180889610858905895298993689618408889406388963818208889086384888570942938688293882094368965809189938658488940963858288809638887490929386488924093639109899609152989990936488964109298918994096328821094989788909638248888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040704.mids PN4.CrossLeaf.Archive.CrossStrict4040704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040704.numeric) 7 92)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1597 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8962
namespace PN4.BankArchive.Chunk8963
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9750065; DFS class starts [4040803, 779899, 54401]; lengths [240, 49, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(2048,4096),(-2560,0),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721417657355625357019259732068490692028416
private noncomputable def shape : Shape := (BankGlue.unpackShape 577 0x6312504788847887884078873886388807887887548840888458088588254097868809788409738688638288809786887548840988458098588124057868873818861888573861888638288388736182888618208589818862318818788388382188805788786885738868873868862438888288745088086388805885884058858688085882450973688658288862385888382880973620958988620951899094982091898623718918970941898189387883288271898850973886288870963842888388096243888823888745096880963828885098096884509809628885098098312578878488788257884798788758882175084884908845088086895808875409809849098450980963889509809871458958845895881458884588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040704.mids PN4.CrossLeaf.Archive.CrossStrict4040704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040704.numeric) 99 157) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040960.mids PN4.CrossLeaf.Archive.CrossStrict4040960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040960.numeric) 0 83))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1659 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8963
namespace PN4.BankArchive.Chunk8964
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9750642; DFS class starts [4041043, 779948, 54401]; lengths [209, 47, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(-2560,0),(2048,4096),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192446435344482535525901195305494380070159075270656
private noncomputable def shape : Shape := (BankGlue.unpackShape 511 0x2036147809588788914588891640975882880978840958288098936147508808850829802982987588588475098093985298290987588582981475885887884758858298788641750828802882388488250838804884381888058858468887509238880923848843888250938468880943688618983885094880946388881758088258858875288098258098588415708820888708298208808852790987809827909388709809812798588279588588063142888914092888931488914288896341258088788250987887881288258884127580880858875888257809870980987588588127888278883142888428884217588875885881788788128827888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4040960.mids PN4.CrossLeaf.Archive.CrossStrict4040960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4040960.numeric) 83 173) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041216.mids PN4.CrossLeaf.Archive.CrossStrict4041216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041216.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1708 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8964
namespace PN4.BankArchive.Chunk8965
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9751153; DFS class starts [4041252, 779995, 54401]; lengths [88, 88, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(-2560,0),(0,4096),(-4096,0),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209598982077800415145850632942072618545116312696311134963130368
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x752940938658198909386188949290936896419899254036189961588993658188965108829812979829798903689618993618896145888584889403615899961095298999361739829873958929896129579498929549798990361899614098899361848896142979829842979829894503689618993618896125888258889036189961728828899362188788962174984987498498718818895038618993689618890368961899632882418887889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041216.mids PN4.CrossLeaf.Archive.CrossStrict4041216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041216.numeric) 36 88)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1755 88)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8965
namespace PN4.BankArchive.Chunk8966
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9751505; DFS class starts [4041340, 780083, 54401]; lengths [158, 138, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-5120,-2560),(0,4096),(-4096,0),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734805168404755097087470295434082526590689261499231072448512
private noncomputable def shape : Shape := (BankGlue.unpackShape 591 0x671452903967918883967918882903967918498798396791849879852903968839688029396798829396798854290396795888396795888029396798829396798840293967915895897982939679108997980293967941888829396794888145290396158788587888396758188581881882906391748829829458883918298639174882987429882983918298502939641888829396488829063941878883986394187888398450293965188129829858829396158788918929063929158488758858839291886391290488993912989502939658488829396418988029639412982981883948829639417889788398174502982989052982985298298452908398290689639892905885887450298298905298298529829845290882903968968902958829588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041216.mids PN4.CrossLeaf.Archive.CrossStrict4041216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041216.numeric) 124 132) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041472.mids PN4.CrossLeaf.Archive.CrossStrict4041472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041472.numeric) 0 26))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1843 138)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8966
namespace PN4.BankArchive.Chunk8967
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9752099; DFS class starts [4041498, 780221, 54401]; lengths [184, 139, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(-2560,0),(0,4096),(-4096,0),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841944417765946040124285930154550113226460647240469602709303296
private noncomputable def shape : Shape := (BankGlue.unpackShape 645 0x452037965188184881887915689648895689642982989379651881848858188795168968961488408989036791588584887918816795849879588657987940888579879488367918584887918879615848858408981588584880237961549895492989149849879165490999965492908899361794958979495891794987949861794952889794952089891794928879492589823796154989549891498498796154908895490298999367914908949058997914984986179492987949059991794929879492089850237961888791488458883618884168865888188237964888794658896893679884679188798688023679148845888794887961458884582988936147988479884188864179288795828818798418798188236794185888794887964158858089188936479188798479886417928879028891879841798798188)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041472.mids PN4.CrossLeaf.Archive.CrossStrict4041472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041472.numeric) 26 184)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00380.records PN4.Certificate.Domain.DomainBlock00380.all_ok 1981 67) (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 0 72))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8967
namespace PN4.BankArchive.Chunk8968
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9752746; DFS class starts [4041682, 780360, 54401]; lengths [280, 19, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(-2560,0),(0,2048),(-4096,-2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849389888770014575693858612455003580003029256755608954105856
private noncomputable def shape : Shape := (BankGlue.unpackShape 597 0x203671584885488408808815488408808854884029829808817588584885788748842988615748848874088088420880882088857408884088288740288238880288288420385883858803883882038838808815784887408884208882885748842888740829808842088088208883675184881488408985184881408884029890897581885188148848867514884881408808840288902889154884028880885408908940238889028891578488740888428828857488488740890894028892089803615488248885488247887884881582885828861524888247887887885247888488247088088788748848812584887882548847888758886315788428885788427888278881527888274884887885278882407889788748883158858288125848878825847888788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041472.mids PN4.CrossLeaf.Archive.CrossStrict4041472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041472.numeric) 210 46) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041728.mids PN4.CrossLeaf.Archive.CrossStrict4041728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041728.numeric) 0 234))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 72 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8968
namespace PN4.BankArchive.Chunk8969
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9753344; DFS class starts [4041962, 780379, 54401]; lengths [823, 190, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721417657355622881101401508858048504950784
private noncomputable def shape : Shape := (BankGlue.unpackShape 2025 0x036174508803983929850880884502982982908850829829088745390298298390296882968853908839029829845290396883968829039618883961888529088290398398174589588452982985829874539895884529829398529829816745028823888021838818388238188183885028828802882388845201838818388081882013883688688138836886788801868818688250188388018388183885088081884750298298925088038838689508808875088298250880885808867450237918879185883188186588823796887918588368818586880237918649881796897964908893186798816886794987928823796185898791689658993618798816886794987985023879838188238798381880237918818794883688184688823796887918488368818468884520316886587885881658886587808858788361858788185881586885688678488788016388863858288388613883858838182882013678088788670880848808788367408858840588588085887488458886740588581880858840582885288288058858288470858920858808870882088836178488745888458298588178874884881674884588878488674518821888582884521888218088188258188588475892588588758825888016382883886324588882458088088488328824888613828832458888245885884883188182488852036188816886488836188816886488806183888638838820361847888188164888647808884788836184788848816488846782887886880618384883818861843888381884750293882938892503861889386185889036188961849798936188961849798950638886388806381828896381889752908829083882503883880386188938648895088068868836714508803988508808845039298903929688950398903929891450298298029829850298829088450293989029396188895029890293989714589588450899580891429588298450298929829089617450288288023881838823888502888028828845201838838808820138836886788838189018688189250388803818838850880887450237987918588368818788902379618887916896058999361879881688679089798950238798388902379879418883688418889405236185878818815868856886780897886183883818823617848870588904588891878488167088408887828867045888904582882889704889042888961382883208982048890893188182488890253648884186888364187888488146888467887886885638886418388838891745029889508829842508803888508808825088088088745029388990529829894250386188990361889618498990568863818899205388386488990586889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041728.mids PN4.CrossLeaf.Archive.CrossStrict4041728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041728.numeric) 234 22) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4041984.mids PN4.CrossLeaf.Archive.CrossStrict4041984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4041984.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4042240.mids PN4.CrossLeaf.Archive.CrossStrict4042240.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4042240.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4042496.mids PN4.CrossLeaf.Archive.CrossStrict4042496.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4042496.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4042752.mids PN4.CrossLeaf.Archive.CrossStrict4042752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4042752.numeric) 0 33)))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 91 190)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8969
namespace PN4.BankArchive.Chunk8970
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9755369; DFS class starts [4042785, 780569, 54401]; lengths [255, 21, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(2048,4096),(-2560,0),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721417657355625357019259011481555464908800
private noncomputable def shape : Shape := (BankGlue.unpackShape 551 0x06312475885808875885884785887882457088088708806886887580885808874588588458858812457088088708808857887088088475885887588824570381883880618886288870138838688368818688061823888388621838882388857088088703886880688688745088068868858088450880885808831247888788245887887881247589588785887488488247508895088088758858088745898458886312470885887588088478878824705889058897058890588947089089078891247058858850880887088088470885887882405738868873688186886218882889075868858688947058895808970890893214788847887881488488124708808878847888247058990588907889740898488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4042752.mids PN4.CrossLeaf.Archive.CrossStrict4042752.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4042752.numeric) 33 223) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043008.mids PN4.CrossLeaf.Archive.CrossStrict4043008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043008.numeric) 0 32))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 281 21)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8970
namespace PN4.BankArchive.Chunk8971
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9755920; DFS class starts [4043040, 780590, 54401]; lengths [294, 26, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(-2560,0),(2048,4096),(-4096,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586048199291082090793359044754657902546035227874000138240
private noncomputable def shape : Shape := (BankGlue.unpackShape 639 0x250367184884185881884188864175885828857887828817887858841587885878818588367458884581888478886745818858845188128808958188471881858878188036417588582987583985298298178878588417887858818861475088288250880885887588288475208808820880882503883880384883848850880887588258884175882588875298298258088588178878288364715885808915829850890298971881808947188180897886417508808825088088088705288288920538843888905889715880891288208984172982588870588920588908917887828850364185888488641288582881884182888634185888412885828818834884188806341278882788818841278882758858878818288341888412882788818863412788827888188412788827089089788182883418884128820898288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043008.mids PN4.CrossLeaf.Archive.CrossStrict4043008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043008.numeric) 32 224) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043264.mids PN4.CrossLeaf.Archive.CrossStrict4043264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043264.numeric) 0 70))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 302 26)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8971
namespace PN4.BankArchive.Chunk8972
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9756560; DFS class starts [4043334, 780616, 54401]; lengths [190, 202, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,4096),(-2560,0),(0,4096),(-4096,0),(0,2368),(-4736,-2368)]
private def inputKey : Nat := 24764442497106841944417765946040124285930154550113226460647961056538204860416
private noncomputable def shape : Shape := (BankGlue.unpackShape 783 0x450237965188142988294885818879561488488961429088298429929893657918879148848879581886579148848879142089828842089828857918879142989248982379651891488958189796514889140298908999367951891089979189679514889014889979518910999023796154929895294939891493958939549897961549290389389954929099993679149528995492889791498492886791495203983880899495997914925999492599589237961549089991490899796049152989999367901495899979149896790491528899979049125898995023796458188848879451886188958689364795888488465879188581886588188237964588887946580899689364798848846795818979588679880237964158298582981884188879461529829088529099299961588588936479158858288791884791887984617952882088879528820988179288792598861798792881798798237964018990894189879460158899961899364790189979847988467901288997901899679089798)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043264.mids PN4.CrossLeaf.Archive.CrossStrict4043264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043264.numeric) 70 186) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043520.mids PN4.CrossLeaf.Archive.CrossStrict4043520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043520.numeric) 0 4))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 328 202)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8972
namespace PN4.BankArchive.Chunk8973
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9757345; DFS class starts [4043524, 780818, 54401]; lengths [343, 71, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,4096),(-2560,0),(0,2048),(-4096,-2048),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849389888770014575693858612455003580003029977342544449662976
private noncomputable def shape : Shape := (BankGlue.unpackShape 827 0x20365714884881408884298871439088392984392983929814290882908842939088293985781887148839814298829865714088840888142088828842088828871402385883882385883880238882388840238587985838823858798583882038838808814203586885861888538836886788803688586885838688203858688385848803883884205388368867888538836886788805838688586388388205838688583848805838858388517488428887488248881742908829842038838808820880887429388298243088088088460888088367514889140398908995148891042982989975189108995189104889965714089891408908997140238838890288990142358688586885838823883889957148891428889701429889910423888288990365127888278882147887884788788178878852882188788651247888788248878821470880688688708808847088068868870880887148848814884885217887887882174884887488488718818863512788891270890897889512089788921047887889917089488931258889251788910788991758889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043520.mids PN4.CrossLeaf.Archive.CrossStrict4043520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043520.numeric) 4 252) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043776.mids PN4.CrossLeaf.Archive.CrossStrict4043776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043776.numeric) 0 91))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 530 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8973
namespace PN4.BankArchive.Chunk8974
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9758175; DFS class starts [4043867, 780889, 54401]; lengths [97, 78, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-2560,-1280),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721411011215643956522037710409682464567296
private noncomputable def shape : Shape := (BankGlue.unpackShape 349 0x6714539290688688392906791888679188853929088392906886885439290688688390298298439029679395898296793949883902968829688145293906581888658298829390612982958829862918829852903968839688293906418888641888854293960582985829808829390688688429396029395848829391890298298293906429888642988871453968895839688453968893958608881452982939689529829845298293968929588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043776.mids PN4.CrossLeaf.Archive.CrossStrict4043776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043776.numeric) 91 97)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 601 78)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8974
namespace PN4.BankArchive.Chunk8975
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9758526; DFS class starts [4043964, 780967, 54401]; lengths [342, 260, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(0,2048),(-2048,0),(0,1184),(-2368,-1184)]
private def inputKey : Nat := 26856453262471087454392349963043276320640940773659306457017060182838472634368
private noncomputable def shape : Shape := (BankGlue.unpackShape 1203 0x145023796581848858879518689164889640888936587818858856781888617948878428881879823796581848858879561889614884298893678581887885678886719918428887918802379614958954939891398394987916549088996549029829899361794987949589791828861794958979495208889179249849879249599499237961549895498913983949879615492989549290889936791498495897918382886179492599879492508895897914928824958949850237968879584188836488845861888823796887945868983688465888820379641858888794615885808896188937964188887946158858088961889036418798848846178878258881879861888364781888488461798792588818798678884520379658148839858879561889614082990884089298937965839418985887956488964129099910899903658792188858856782888679214884884188879218883658784189878865792887942199189218985798792488803279653914929849299939518896795249198498979382589827965149290839949299996795249108908949188979254919895498932796495391298993949589679492538895897932882498827964951029389999967949251089995189979249518994918950237965888795846188983658488854884679888237964888794586189983648884658798588688023796415883988488794615298290995299299961889364781588884884679215885891887921988679188798237964539839189848879465018991099996189936479258888488467925189089588792588867888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4043776.mids PN4.CrossLeaf.Archive.CrossStrict4043776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4043776.numeric) 188 68) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044032.mids PN4.CrossLeaf.Archive.CrossStrict4044032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044032.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044288.mids PN4.CrossLeaf.Archive.CrossStrict4044288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044288.numeric) 0 18)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 679 260)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8975
namespace PN4.BankArchive.Chunk8976
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9759732; DFS class starts [4044306, 781227, 54401]; lengths [243, 9, 3]. -/
def input : Box := [(12288,14336),(7680,8960),(0,2048),(-1280,0),(0,1024),(-2048,-1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406878411375030502024605169726104483228207708037871405395968
private noncomputable def shape : Shape := (BankGlue.unpackShape 509 0x2036517887848817488408887408884029829808298518817887848856178488748840888178878488617408808840288288082887405828858382880858288402583888258a58388208583880881748842888740838808842083880882088836571881848871488439881439884392983929851881788784885617848874884288817887848861740888420888288740583828858388058388842058a58a058388588205838858808817488428887438088388423808868823888063518812488824088885182488812408888240878808847888358288528821848818863521888214884881885218882148847088088788187883582885288218488188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044288.mids PN4.CrossLeaf.Archive.CrossStrict4044288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044288.numeric) 18 238) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044544.mids PN4.CrossLeaf.Archive.CrossStrict4044544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044544.numeric) 0 5))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 939 9)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 129 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8976
namespace PN4.BankArchive.Chunk8977
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9760241; DFS class starts [4044549, 781236, 54404]; lengths [658, 153, 111]. -/
def input : Box := [(12288,14336),(7680,8960),(0,2048),(-1280,0),(0,1024),(-1024,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976492586223595538384692176415371717433119469366079942656
private noncomputable def shape : Shape := (BankGlue.unpackShape 1843 0x203617450880398392985088088450298298029829398508298029829874539068862988390679a8679a29853908839068862988540293982939a029829398429039aa29039839a174395898452983929858398739458958854392983929843929839298617450218882183881838801288238838821388a1838688502882388802188821838818388450218a1882a1868802a18a2aa502188821838882018aa01881868875402379aa36881858a32a658a82a158aa0238798381882379879a368818488402a36a188aa02379aa3688184a82a3618a814a8a4a520aa0618a3886a38a2a0aa147508298925086890618896a950880868975088082982508808689580884570382983689296892038aa06886a8792a06a9a7503829838298038298368829688250638896a906a9a5086880638886a8361745390883902982985398390884529398293908852982939874539062988629883906a298679a29853908839062988629884539290a6882939a5392908829390a68817439589843929839298739458958843952982983929861745027918818388279388188021388a1838a2379818a1838688502388828820381883880183881884520a18a018688186882a0a18a25018388183880a18a50188801868818688745032a6a82aa32a678882a58a0aa5023798a3688458a823879a3848802a36a8a2a3648884a84a52a06a38864a8388a1475382989256088960aa956886088975382982968825638896380889586887453608880296892989536088802982983608882908842536a9aa560a3883886a9253608890a6896a956088860a838806312450880878858088458882540788387880878840783883878688078878845788788587881245087880788718818288508808788475885887882450738862888738618886218a82880736881868862a8238887361888618a1882a61888507887388688073882688873868826488887450880868858088450880885808832148854884881878821450880879858088457088088796088957887088088174888745898458886312457887885878845888245738088386887380883860888578873883808847588588788124570880887018880182882885788708808847588588788245703868838688026a882688870361888618a18836886188802a618882a688570388802882887038488388026a88268887450880688858088458208885883214884638886881868821457887985884576886887960889578867888174888745898488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044544.mids PN4.CrossLeaf.Archive.CrossStrict4044544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044544.numeric) 5 251) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4044800.mids PN4.CrossLeaf.Archive.CrossStrict4044800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4044800.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045056.mids PN4.CrossLeaf.Archive.CrossStrict4045056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045056.numeric) 0 151)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 948 153)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 132 111)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8977
namespace PN4.BankArchive.Chunk8978
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9762084; DFS class starts [4045207, 781389, 54515]; lengths [288, 13, 3]. -/
def input : Box := [(12288,14336),(7680,8960),(0,2048),(-1280,0),(1024,2048),(-2048,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976491089668755223072543020980022177966097274003928412160
private noncomputable def shape : Shape := (BankGlue.unpackShape 607 0x52036458187885884588864518817887828858188458187885883645878188588458884651881788782885818788658188588063458884581888384582888634588845821888838428882036417588582987583985298298178878588417887858818846175088088520888208887502882880288243888852084388808820438884a808468881758825888750880829825088088588617828875882588817887828836417588582987583985298298178878841788783981884617528828825808858875028880243888828852043888488088204a84a804888175882588875388298256896088958861782887588258881788788064312882588812588825088087887883188182883418884218588188288643128827888215885788788187883188218883428884218588188288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045056.mids PN4.CrossLeaf.Archive.CrossStrict4045056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045056.numeric) 151 105) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045312.mids PN4.CrossLeaf.Archive.CrossStrict4045312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045312.numeric) 0 183))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1101 13)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 243 3)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8978
namespace PN4.BankArchive.Chunk8979
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9762693; DFS class starts [4045495, 781402, 54518]; lengths [234, 71, 16]. -/
def input : Box := [(12288,14336),(8960,10240),(0,2048),(-1280,0),(0,1024),(-2048,-1024),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406878411375030502024605169726104483228208068331339153174528
private noncomputable def shape : Shape := (BankGlue.unpackShape 641 0x2036571881488488714390883983940888412908829390881298298578873918839294885671488488421881881288288718821884886714058238838852882a38802885828840582388852882a3880288258884210aa0aa105838858a058a58a1205838858a08586882058a58a085887140388382980884380829829824103883880838810880884108860888108883657488148897439108993918941392908991392989578873948839291895674189189142888971892189189674105832882a8991058288994120a9058a9912058a9058899741380298991089924138089910899146089889063524888241788788188418885241888788241078878870880881087887887418884188835823888524888241788788188788635218982143888918952189189214708908978089971891893582388852189821478889788)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045312.mids PN4.CrossLeaf.Archive.CrossStrict4045312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045312.numeric) 183 73) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045568.mids PN4.CrossLeaf.Archive.CrossStrict4045568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045568.numeric) 0 161))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1114 71)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 246 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8979
namespace PN4.BankArchive.Chunk8980
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9763334; DFS class starts [4045729, 781473, 54534]; lengths [507, 187, 146]. -/
def input : Box := [(12288,14336),(8960,10240),(0,2048),(-1280,0),(0,1024),(-1024,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976492586223595538384692176415371717433479762833827721216
private noncomputable def shape : Shape := (BankGlue.unpackShape 1679 0x2036754391062988678a2980629886a81390688678298839068867888439106a298a0aa13906782988678a298390629886a854129390aa39a1293908a293908a41aa129390aa2939a7395416886881884916886883952946188818829461889618886754102a36a8aa02a3aaa102379aa3688584a82a3658a84a588023aa3688584a82a36a8a41aa102a36a488aa02a3aaa54a2a10aa0aaa7541360298298088029688296a93602982982982906886a8136088802982983608882908849136029829829802964889296a93629088829608a82541aa106a9a6a94a1aa5416a0886a38088106886a8608a38841aa16a0886a380883674539106a8993910a9953910678889939106a2989945139a91a95139290a99139a97394516889951891688939429518961899296581898674510a99a51032a6a82a4a5889901a994a52a10a99a7451360298908906a29999951036882989910362988296a89924a510a991a94516a3808991a95160a98916a089906325413788078878837887088608881380878838780884137868807688688678a83786886708808a788137880788788378876088860888457188188718816888758188581882451073688658288862a82388873658886582a85886a2a870368865888365888658a802a6882a688170362a8862a1882a8362a886a2a80aa70362a8862a0982a836a8a0aa5107388628887386886248888703883868802688826a88170638488388364888642a888026a3886882a68870368864888368864a8802a6882a688745108688088106288862388880688628885108808810880884510882088810288268882086888158088582088832654381888438188381883858498765888648882451760888608887608886088817960388a97960388a95170886887688688176088860888763888608887451889581884518818818863245137887089089913786880678a89951738838891378807889945178897189189715889158892451703658886582a88902a6889917036a86aa90a995170386889026a8899107364888642a8882a688997451089910628889915089089945108991026888991580899326453818938189381893845898674881898245176089860898917960a9991576886886708908978897451899189415889189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045568.mids PN4.CrossLeaf.Archive.CrossStrict4045568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045568.numeric) 161 95) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4045824.mids PN4.CrossLeaf.Archive.CrossStrict4045824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4045824.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046080.mids PN4.CrossLeaf.Archive.CrossStrict4046080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046080.numeric) 0 156)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1185 187)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 262 146)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8980
namespace PN4.BankArchive.Chunk8981
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9765013; DFS class starts [4046236, 781660, 54680]; lengths [322, 86, 16]. -/
def input : Box := [(12288,14336),(8960,10240),(0,2048),(-1280,0),(1024,2048),(-2048,0),(0,1184),(-1184,0)]
private def inputKey : Nat := 28948432107745548406976491089668755223072543020980022177966457567471676190720
private noncomputable def shape : Shape := (BankGlue.unpackShape 847 0x5203654788847188188788584788854678818868846710882881208882881782887828867818818836458781895884587888456788788671089921089918971892189856886788788063584288845821888588358845828886345828884582189883842588882036471539839088539839088152982939088529829390887188158858847391883929188781884671502882488802438884388824a843888502882488802438884388842a38885120438884a80846888204a84a808488120aa0468884a820aa04a84a87152983688298529838298215088608895608896380889150886088858608886715885881258858858288178288782883647513989139089951392989129089975881588947395883929878846751042888991042a3882889952104a8991048899210a99104a899751089901382989925108990168999158089967518918925189189189701899218980643215878858388178882150878870880885788708808871588818832188821887883426888842158788587887882188863421758858891892788842510899107889971891892189834268888421586889788288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046080.mids PN4.CrossLeaf.Archive.CrossStrict4046080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046080.numeric) 156 100) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046336.mids PN4.CrossLeaf.Archive.CrossStrict4046336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046336.numeric) 0 222))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1372 86)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block53 PN4.Local.CapBoxData.ok53 408 16)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8981
namespace PN4.BankArchive.Chunk8982
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9765860; DFS class starts [4046558, 781746, 54696]; lengths [198, 120, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-1280,0),(0,2048),(-2048,0),(1184,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655771281674505890230787102992334534911965784849427810136985989120
private noncomputable def shape : Shape := (BankGlue.unpackShape 635 0x17453296088829065889658899529380882936880648896488842503658896518814884298893658896518817987929893601788397829817883978649899061497929849792958996149792984979296899506382588886382588886032882149849689187883288214984981889250386458889386458889360488488906417987929818896417987929818895063888638886038428883842888380887453296088829605885879808895293808829360888064889648882453605839858398960529829618895798792961899936039765899629893976498962989960296549188994979296158999953608890658429889645879889360439884398890642918818896479296897989456308802586888258688838088630288288026495899768982649189976898956038838838860382468888384288838088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046336.mids PN4.CrossLeaf.Archive.CrossStrict4046336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046336.numeric) 222 34) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046592.mids PN4.CrossLeaf.Archive.CrossStrict4046592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046592.numeric) 0 164))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1458 120)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8982
namespace PN4.BankArchive.Chunk8983
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9766495; DFS class starts [4046756, 781866, 54696]; lengths [226, 185, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(-2560,0),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721417657355622881101402229444984000509952
private noncomputable def shape : Shape := (BankGlue.unpackShape 821 0x36701453929839296798853929839298990415293965888293962918989152939829396889971405899058899140529829890298996704152379658189879568961899367858886587818978588237961058999189796105498999936791089979089679104999979109999152379879458883688468882379648887946018999689364788884678189798688990415236578189718910899587801899567189189189617089048899178089963582189852882108991893588582189823671045885889910452982985829899710488991045888996170452882388388582889045218982189189528821898991074589588425868958825888996321047888991089921045878858899104889932148891892104889910899915236458788848846587818958788658886348845888384882364718910899788478189846710899102889917808996708918918964321898218918938288384218988997041529386889915298293868899042153689658018999367839089961049798999915638288863821898992153864889368964189899156886388899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046592.mids PN4.CrossLeaf.Archive.CrossStrict4046592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046592.numeric) 164 92) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046848.mids PN4.CrossLeaf.Archive.CrossStrict4046848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046848.numeric) 0 134))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1578 185)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8983
namespace PN4.BankArchive.Chunk8984
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9767316; DFS class starts [4046982, 782051, 54696]; lengths [603, 91, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(2048,4096),(-2560,0),(0,2048),(-2048,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586051192400762721417657355625357019259732068490960465920
private noncomputable def shape : Shape := (BankGlue.unpackShape 1387 0x0632145738088068868873688608886038288382883808857388088738088608884573860888638088873688602882888603828838278883808857388608887380886088871458688588458608885881458688588458608885882145703658886581885883658886581888062385818838838288623858188388382887036128827988861249882495894981824988361288279888612498824979849821849880623187881788745888488387188832882187888623187881788745888488387883288271888857038688386880623888862888706384188838863841888388062438188882388862438888238884570365888658248885883658886582189858806235885878838838288623588587883883825888703627958949828862495188949589249589498362794984982886249791894918924918949806237458884887451881881884588188378874888328827488886237418981897451891891894189189378874888327888274189888750386883868806348842188883848863488427988838850623888862388838806243878884882388862348847888488238887145068868806382188838863828885088068868845063888638880638279883886382798838850880638886388814508806288862888508808845068868806288862788885088088321458798788457887987858871488488184882174508895088608884560888603883889508860888745638088895688608884560888603828838288956886088871458958845895881458858845868958863214075838858638889705889058899147058890588907889920415736886588862388838873627988862189189218986231891788938838278889157388688763848886248888997140568863888905889914058688905889932140588908991788921407589586899075885889971408908991408989)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4046848.mids PN4.CrossLeaf.Archive.CrossStrict4046848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4046848.numeric) 134 122) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047104.mids PN4.CrossLeaf.Archive.CrossStrict4047104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047104.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047360.mids PN4.CrossLeaf.Archive.CrossStrict4047360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047360.numeric) 0 225)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1763 91)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8984
namespace PN4.BankArchive.Chunk8985
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9768703; DFS class starts [4047585, 782142, 54696]; lengths [437, 85, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,4096),(-2560,0),(2048,4096),(-4096,0),(0,2368),(-2368,0)]
private def inputKey : Nat := 28948400187655763849586048199291082090793359044754657902546755814809495695360
private noncomputable def shape : Shape := (BankGlue.unpackShape 1043 0x52036457887188129829875885884581881886457188188712882881208882088857887188188451881782887298288158858788367458189845818958847858878864758108995189102889975885818947581895810899785880364581828858845888645288217888188581884258188788288634581895884518921788918958288341898425818978828820364715398390885390880398398152982908852908829088715885881582985829847158839588129829817887886417520388388088203848838488043888438882503846888384688804368861888388436886188838850488488046888468887502388823888023847988438882438798843888520438588843868880468884882043688678883884368867888388046388884638888715828850880881258088588258088588417529829088253808803883885868875290882908825088038838850880881758825888758825888364701588990152982989970890189947189108997808964701528823884889901253884386888584688899710588991028899470158298990125888997018990189906342175885887588588178878812882788842157808870880885708808870880881758858875885882178858818834218878828842175885887588588718818821881886342017889918927888420175885889907189189920189918934218988420189978820898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047360.mids PN4.CrossLeaf.Archive.CrossStrict4047360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047360.numeric) 225 31) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047616.mids PN4.CrossLeaf.Archive.CrossStrict4047616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047616.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047872.mids PN4.CrossLeaf.Archive.CrossStrict4047872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047872.numeric) 0 150)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1854 85)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8985
namespace PN4.BankArchive.Chunk8986
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9769746; DFS class starts [4048022, 782227, 54696]; lengths [223, 200, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(-2560,0),(0,4096),(-4096,0),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209598982077800415145850632942072618545116312696300140115292160
private noncomputable def shape : Shape := (BankGlue.unpackShape 845 0x17450293689617989929368967918999052938689293689641888929538648893864188894250361588588961548847988548847929879893678188961579879488579879488903617849874984989614979298497929599936749849188961497929849792989503628896217887887889631882185887889063218882149874994987188188963249882149849871888925036896418889368964188890364188896412987929818893647888964129879298188905386488963841888956384889638428889745029368965198791989293689617999990529386498929368964187998929538648893689640898924503658188965129829812948829798936178899615798792989903671394983949812982989614979295892949795899361749849899614979290899905364889645818298188936418889641792982979812982989536488964791897989364189896401798990189994503628896258788788936189962158788978890362188788962714984981498498718498188963218918921497889718918990536896248889632882478884889563842888963842189889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4047872.mids PN4.CrossLeaf.Archive.CrossStrict4047872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4047872.numeric) 150 106) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048128.mids PN4.CrossLeaf.Archive.CrossStrict4048128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048128.numeric) 0 117))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00381.records PN4.Certificate.Domain.DomainBlock00381.all_ok 1939 109) (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 0 91))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8986
namespace PN4.BankArchive.Chunk8987
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9770592; DFS class starts [4048245, 782427, 54696]; lengths [792, 146, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(-5120,0),(0,4096),(-4096,0),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734805168404755097087483587714045327585133304816847527370752
private noncomputable def shape : Shape := (BankGlue.unpackShape 1875 0x361574023888238688388028823888420688638880868820868808874023861888638882368861858986381888203883861888068863888420638188863818788388068863888206886381888088754023868838823865888386880238882386883884203688618983688615895898063818986381888203861898386188806388863888452063888638188806886882063818938863188718821888388063888638885206886388808820638189863818880688688175428828849209808845288208882580885887542088088288492088088254088840880884058858808861745023188186883818823618588816588865808858836188861858818802318658981688608589088631881879838188236158950889185891605894987986549088979249886317987981798794983188187985023883882318818488381882031868818688361848881648886479884880138864888641838883884250638188388631878817887588838187880613883788788381878863178872488828817248882887240888488248883187887182881885063888638788806738883886738188388788250388638488388061848838864138838788188387885086880688648887450236189865818918936189861891892365188148848818865188140888409809851881798798361858886158798587981882036158991896109549899179098936154989549288917982589861497925898497925895891792498879249849806317989179893189179896379182887912498824988379879188520318918936488846581881886880384883688648882036189189641891891488936415885881884188864179288792881884179879818806438189388384886437887198838838479884250631891788938189631788788751881288288258188837887188288063174888917092882889318971891896371248882458888214884881887214580880884580985881488488214588845888188371882887214884881882188850638788388673888388067381893887388867328821888388738882506388388634884788838788061438889387886437188871828828873882883788742888850688678880678886748888174250938689950938892509388096388950880968942503886388906388963878895088088250880868950880887425038689386188995038838689925038838689038619996384188895086890689638892450386896387889063878896387288895038868906388963889405868956886890588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048128.mids PN4.CrossLeaf.Archive.CrossStrict4048128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048128.numeric) 117 139) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048384.mids PN4.CrossLeaf.Archive.CrossStrict4048384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048384.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048640.mids PN4.CrossLeaf.Archive.CrossStrict4048640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048640.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048896.mids PN4.CrossLeaf.Archive.CrossStrict4048896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048896.numeric) 0 141))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 91 146)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8987
namespace PN4.BankArchive.Chunk8988
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9772469; DFS class starts [4049037, 782573, 54696]; lengths [220, 13, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(4096,8192),(-5120,-2560),(0,4096),(-4096,0),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056036871014427799355331396343935137698793949187467142615822336
private noncomputable def shape : Shape := (BankGlue.unpackShape 465 0x174520386188838678880386886388820368861879883688617987988063818886381888052388388238618886388825386886384888568863888245063818886382888063821878878838863821888388506388868806384888638884506886880638886388850880688688745023865888386882386189863888023688617987988638798826381798938863818980523868868826384188886388825386886384888568868824506387888638189388063288271881887883878863189217889788382885063888638880638428888638488840563888638788856388863878880586885688688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4048896.mids PN4.CrossLeaf.Archive.CrossStrict4048896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4048896.numeric) 141 115) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049152.mids PN4.CrossLeaf.Archive.CrossStrict4049152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049152.numeric) 0 105))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 237 13)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8988
namespace PN4.BankArchive.Chunk8989
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9772934; DFS class starts [4049257, 782586, 54696]; lengths [692, 155, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(4096,8192),(-2560,0),(0,4096),(-4096,0),(0,2368),(-4736,0)]
private def inputKey : Nat := 28948336346502056036871014427799355331409636417919643989194929777217932128256
private noncomputable def shape : Shape := (BankGlue.unpackShape 1693 0x1742503615885848818861584885488428881488584883617987981886158488584099814884880361498497981828861492798849258979814982498798631498497981492798849207989089318498149849288506318814887488838188631881879838188063179879817987928831881798798631498288149879288381828825036488846188883648884618886880634188841828818834884188864318818288388384188805643888864183888438885641888864183888488245063128878817288872588828837887188863218788788718288218883788728880631278882748848878871248882458858848821488458881883278887218488821888632148874888718882174884887408984887184881883278882718488188788506348841888388643828883880643188182881883842888642381883882884388845067388878867388878806738288288738886738288288738880568864888568864888742503651881488488588651488488142798828847929828851881288288361587989189651488914089089915828890361492798798249798794981249882498861492579897958924957989794958921497984979879149849863014928899049217989791999310899204918990791899056375888792588838798637921888792149849849837987921888563179897199189387986379218987921498918937987928820536458888465818818868863412882881884125887982587997981883488412882881885364888645818984886340189984018990893840898056384788838864379879838838479885643888388643828838838488245063758288258887258188588258188837887258882886371288921898712588892189837887218982880637214588845888188214884881887214580885884508808858814884588821458884588818837218882887214884589818821888632714889148897189189721405889089914889214089891893271898788721488918921898506347888478883878863428884788838788064327888721888288238883788742888863421898842708987882883288247888840567382883887886732882188823888738885673828828878867328821898238887388805678886748887885678886748888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049152.mids PN4.CrossLeaf.Archive.CrossStrict4049152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049152.numeric) 105 151) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049408.mids PN4.CrossLeaf.Archive.CrossStrict4049408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049408.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049664.mids PN4.CrossLeaf.Archive.CrossStrict4049664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049664.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049920.mids PN4.CrossLeaf.Archive.CrossStrict4049920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049920.numeric) 0 29))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 250 155)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8989
namespace PN4.BankArchive.Chunk8990
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9774627; DFS class starts [4049949, 782741, 54696]; lengths [149, 54, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(4096,8192),(-5120,0),(0,4096),(-4096,0),(2368,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476209598982077800415145850632941869799400915510997307681522348032
private noncomputable def shape : Shape := (BankGlue.unpackShape 405 0x317420589589058958902588825888240588588058858840858808870425895892588842589589258882405885880588588045888488714205386188995386999056899568992053886388956896388905868958824053867989953861899905386896384288895638896388940563889956388990568963889586891245063889638788906387889638278889056886388956886388940586895868905885882405638788963872888956387889638278889056388863878895638886388940568868956886890588588)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049920.mids PN4.CrossLeaf.Archive.CrossStrict4049920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049920.numeric) 29 149)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 405 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8990
namespace PN4.BankArchive.Chunk8991
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 9775034; DFS class starts [4050098, 782795, 54696]; lengths [269, 40, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(-5120,0),(4096,8192),(-8192,-4096),(0,4736),(-4736,0)]
private def inputKey : Nat := 28948336347476194734412843560074068278495254253348498440543813573106267611136
private noncomputable def shape : Shape := (BankGlue.unpackShape 617 0x03176458298582984588588645298298582984582982986754298842982985429829842908829875488429808852982948816745208882088088250880885882450880388388508808845088088588729458098588245808858088458088588674520880882083880882508808858825408808840388381880884508808858872945808858825408808840880884580885883176452980885808840880886452980298298582984580880886745298029829858088450880298298580887405882980884580880881674502882880288288528820888452088088203868838788038838825088088580884705829829588250880885808870298298208808867450288802388828850880288845208808820384883880388388528820880884705298298582982508808858088702982982088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4049920.mids PN4.CrossLeaf.Archive.CrossStrict4049920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4049920.numeric) 178 78) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4050176.mids PN4.CrossLeaf.Archive.CrossStrict4050176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4050176.numeric) 0 191))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00382.records PN4.Certificate.Domain.DomainBlock00382.all_ok 459 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk8991
