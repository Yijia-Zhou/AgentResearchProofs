import CrossFrames2463744
import CrossFrames2465792
import CrossFrames2467840
import CrossFrames2469888
import CrossFrames2471936
import CrossFrames2473984
import DomainBlock00211
import DomainBlock00212
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData029
namespace PN4.BankArchive.Chunk5280
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5855812; DFS class starts [2464459, 433468, 30013]; lengths [123, 65, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-5120),(-4096,0),(0,4096),(-2368,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132688382699027418105362575668597187723168051109335156927112429568
private noncomputable def shape : Shape := (BankGlue.unpackShape 375 0x435027948683987948619818827948879486880279688796848188279879488052794887948169882798796848852879488287983502794619839188979461959813098098359889279403988979461881088890267919879148539884858867941985198879415388858815309809838853888279658848588796485884188510888188520793418891489879348980794136909869836888979436888920679198793188879684880679481987914388358884838879648848188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464256.mids PN4.CrossLeaf.Archive.CrossStrict2464256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464256.numeric) 203 53) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464512.mids PN4.CrossLeaf.Archive.CrossStrict2464512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464512.numeric) 0 70))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1340 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5280
namespace PN4.BankArchive.Chunk5281
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5856189; DFS class starts [2464582, 433533, 30013]; lengths [195, 29, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-7680),(-4096,-2048),(0,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867309671310647757453631232130912010265511979970054864896
private noncomputable def shape : Shape := (BankGlue.unpackShape 447 0x502746839861398839188641398813958839839418812908829588746188138886135888588130588805888358858864153888588153029880288830888530980983884130588588058883588588135029784868188297848802968788298502878486882878802868828835092980985092880982748680886480588840398803988746886188018886418810588858840138888013588588358881880267188158887148398815398398539886748188154888588741881538885881453888530298808838845885309888267887488485886785887481884188150888588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464512.mids PN4.CrossLeaf.Archive.CrossStrict2464512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464512.numeric) 70 186) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464768.mids PN4.CrossLeaf.Archive.CrossStrict2464768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464768.numeric) 0 9))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1405 29)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5281
namespace PN4.BankArchive.Chunk5282
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5856639; DFS class starts [2464777, 433562, 30013]; lengths [34, 15, 0]. -/
def input : Box := [(0,2048),(0,2560),(8192,10240),(-10240,-7680),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606648640982929034878697322476406166274048
private noncomputable def shape : Shape := (BankGlue.unpackShape 97 0x6139745882959829548088488395748929488782983917294088508808829450880885039880887294858829548098488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464768.mids PN4.CrossLeaf.Archive.CrossStrict2464768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464768.numeric) 9 34)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1434 15)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5282
namespace PN4.BankArchive.Chunk5283
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5856737; DFS class starts [2464811, 433577, 30013]; lengths [75, 62, 0]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(-10240,-7680),(-2048,0),(0,2048),(-2368,-1184),(-2368,0)]
private def inputKey : Nat := 28948400186194540938704073253647615728611665233456620980327285460361937960960
private noncomputable def shape : Shape := (BankGlue.unpackShape 273 0x174530980983098098593092982098098543029694878518882968487882069880694878588684883029695914798948929695904898206932959886938806959134898388695948943029698298028883029695148888296882088069518888745309828838859329098288543092982098098329096915989209809169893409829098428828098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464768.mids PN4.CrossLeaf.Archive.CrossStrict2464768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464768.numeric) 43 75)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1449 62)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5283
namespace PN4.BankArchive.Chunk5284
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5857010; DFS class starts [2464886, 433639, 30013]; lengths [634, 267, 20]. -/
def input : Box := [(0,2048),(0,2560),(10240,12288),(-10240,-7680),(-2048,0),(0,2048),(-1184,0),(-2368,0)]
private def inputKey : Nat := 28948400186681617719759604939955510988223318060808547461743671345329989500928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1841 0x714350297948681882978802979688298052879486882879852882883502979461981392983989297940688890297965481988451888512909881882976886848058882507934892887938807968885079436818818897943889079654888458853188887868480884350929809852809828098350929791489929097818952098097914899209809189134502974681886158881392983986415888152903988298529398841392985398812950394883980398398529390982939829748680188846808860588801295882988029648578887485188845188851290882981882964887848588529061745293909829398592909398542903969a39829039a3969a42903988293906988745293982985929398542939098293909698429398293909874129539079880398398295390983981295039a3979a03979a3978688295390918939098129450a394788a0396aa39684885a0a396aa294539091488939098539091a939091896074188591885412988129398293981482984887485985481884880741295882981295398829588142953983982953902888398429539882953983987481881429829588482982906514782987298293984788788148885174290882903983982940398398390688874298293982943983909817482982948398748829488650481888850748188148298488781880178888452074838836848298688784838807468863883188864388315888188431888312850888285881288874868846886038883018888206878388688064857888748588458853188886878485882503296178588788174884858878588268861881788832960880788828688065388832951888288683885036174528885928852480884088069a69828480887458859852488480982848871428058882508885079a79807968884285882588509809812450888502888088450a4838806838885a0a68824588509884509809850918909861748285982588548088488748288528488817428828508882485884508885038880887482858824884588509883067481881548885887418812888124884858828488678588748812888067488128887481881284882886788781880651348288788348881885317482882848088748828488174882848878813782887883788865038888530178887880188801888345092917848688929096818952909167488098709809892909168578889542098091786889209138890916309883098788942098091892098091685889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2464768.mids PN4.CrossLeaf.Archive.CrossStrict2464768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2464768.numeric) 118 138) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465024.mids PN4.CrossLeaf.Archive.CrossStrict2465024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465024.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465280.mids PN4.CrossLeaf.Archive.CrossStrict2465280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465280.numeric) 0 240)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1511 267)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 317 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5284
namespace PN4.BankArchive.Chunk5285
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5858851; DFS class starts [2465520, 433906, 30033]; lengths [137, 27, 0]. -/
def input : Box := [(2048,4096),(0,2560),(8192,12288),(-10240,-7680),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606648640982931510758775893236956098742272
private noncomputable def shape : Shape := (BankGlue.unpackShape 327 0x267403988395983952948188188740398839018883912904888290488867410588850888059138885918850413883881329698286983298288418813883884103888088103888038887401358828835888188013529798298258858835298852888138838801435290788829852878828835290748868488829680885208807488688828688345298852910888298452888528188288143588588358858843883588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465280.mids PN4.CrossLeaf.Archive.CrossStrict2465280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465280.numeric) 240 16) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465536.mids PN4.CrossLeaf.Archive.CrossStrict2465536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465536.numeric) 0 121))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1778 27)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5285
namespace PN4.BankArchive.Chunk5286
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5859178; DFS class starts [2465657, 433933, 30033]; lengths [163, 34, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-10240,-7680),(-2048,0),(2048,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867312664511673634207685883553287737226716099945447833600
private noncomputable def shape : Shape := (BankGlue.unpackShape 393 0x026513978839813988153972948829488397885397829839788651743883098834808848288748388348848817488388488157430298808830296879829820880687988340296857888298029685178888296858842088068882068880685188868874388308828834088029884088288574309883290982809834290982909842809828098748388348848826574883981885748398391887188188654781881078887881488857410888013883881881043883884880438838848817488048887488088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465536.mids PN4.CrossLeaf.Archive.CrossStrict2465536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465536.numeric) 121 135) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465792.mids PN4.CrossLeaf.Archive.CrossStrict2465792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465792.numeric) 0 28))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1805 34)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5286
namespace PN4.BankArchive.Chunk5287
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5859571; DFS class starts [2465820, 433967, 30033]; lengths [539, 28, 0]. -/
def input : Box := [(0,4096),(0,2560),(8192,12288),(-7680,-5120),(-4096,0),(0,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867309671356319683633514431106722356533638134409619062784
private noncomputable def shape : Shape := (BankGlue.unpackShape 1133 0x45027348688188361881482884886818874681886138881308883886413888135088858835888314088208805885884852882881482808848288274883486884887486838864831888438831088818802618871881388867488148887148388488143883528888348882687818864878874881483884885203162788748854888278488748588458850888628785887284882848588126886788784886287882878837468828188628188281088827887488681880316745288859280985420880698820880693159888693884288280887420880588588250880885079348987938807936888788245038880885032868883880388845037488684818878878388068378886885036174882858878817284882848878284881687886883607888780288868806358883152888883685888674588598542809828098482887428588258850980984520980982809852098091388920980981674588285984528885280882887428088258850880882458850888450880885031888808867485985482884887428828588248588458850988367418810598859810458852888488548088874108881028588802888104285882853888482880458852888488746818861881088861480885881028488288028488820613588858831287858852888128788865388831288818806153748848878838853488881357428828088248840880688874884887485885284888357482884288288788578288788651483883881881743883588835048888088357808878857888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2465792.mids PN4.CrossLeaf.Archive.CrossStrict2465792.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2465792.numeric) 28 228) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466048.mids PN4.CrossLeaf.Archive.CrossStrict2466048.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466048.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466304.mids PN4.CrossLeaf.Archive.CrossStrict2466304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466304.numeric) 0 55)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1839 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5287
namespace PN4.BankArchive.Chunk5288
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5860704; DFS class starts [2466359, 433995, 30033]; lengths [102, 71, 0]. -/
def input : Box := [(0,4096),(2560,5120),(8192,12288),(-10240,-5120),(-4096,0),(0,4096),(-2368,0),(-4736,0)]
private def inputKey : Nat := 28948336345527902475152275899864593621148079055524633743942019228523531616256
private noncomputable def shape : Shape := (BankGlue.unpackShape 345 0x743509279879809288509288092883509279148997914899092796887916848895209791890979148992091890914889345092748189168488974816889164884809890926878861891788952091396578887829890916478538885379879838874098098093889209651898153988909615488891574883887889452091783889091748868488909218916889520913687886889091634858848837488509887858892091688909168358889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466304.mids PN4.CrossLeaf.Archive.CrossStrict2466304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466304.numeric) 55 102)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1867 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5288
namespace PN4.BankArchive.Chunk5289
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5861051; DFS class starts [2466461, 434066, 30033]; lengths [147, 84, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-5120),(-4096,0),(0,4096),(-4736,-2368),(-4736,0)]
private def inputKey : Nat := 28948336344553748913041212527248803101924773400825732616823532118665852895232
private noncomputable def shape : Shape := (BankGlue.unpackShape 461 0x47350924884880928850928488092883502694781887198513888188694781887198153988588269478878518886947881788588026954888695488826986985026947818871981588869478188179588788269487818869481880269485886918826986985793026959147938894788969159479398959478892695941788896959147889489026914795989475985989691459793889459788926941598598969159489594893709269485986954898026951483884881886951483984881882695481888695188870926948869488026951488488188695148388488188269518886951888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466304.mids PN4.CrossLeaf.Archive.CrossStrict2466304.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466304.numeric) 157 99) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466560.mids PN4.CrossLeaf.Archive.CrossStrict2466560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466560.numeric) 0 48))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 1938 84)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5289
namespace PN4.BankArchive.Chunk5290
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5861513; DFS class starts [2466608, 434150, 30033]; lengths [193, 98, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-5120),(-4096,0),(0,4096),(-2368,0),(-4736,-2368)]
private def inputKey : Nat := 24764442496132688382699027418105362575668597187728119886824340403941032345600
private noncomputable def shape : Shape := (BankGlue.unpackShape 581 0x43502794688619813888794688619813988279486818879486818802796848188796848188279486887968488502794816988794188169868827948688794868802796848188796488148882794887968488350279461959813095980983598598979416939590986398395989279461088810388838897941639839839688902679419851981987941538885881530980983885309883886791948588791453988539098398458853983982796485188841881508885088864798579188879143985088848539885027941693098098638838897914693598098946598388927946188138889794618810888902679194887914538885309883884835888619794887914588530988388485388826487918879418815888647981798879148588488)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466560.mids PN4.CrossLeaf.Archive.CrossStrict2466560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466560.numeric) 48 193)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00211.records PN4.Certificate.Domain.DomainBlock00211.all_ok 2022 26) (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 0 72))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5290
namespace PN4.BankArchive.Chunk5291
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5862095; DFS class starts [2466801, 434248, 30033]; lengths [559, 65, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-5120),(-4096,-2048),(0,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867309671310647757466923512093713004709555297586778226688
private noncomputable def shape : Shape := (BankGlue.unpackShape 1247 0x35027461881388861538885881305885880588588350988588641538885388815306928828806928883088088530980983884130578885880588588350988509881350728488248681884868188278486887848688026878868784882688688507288248681884868188278488784880628827887882883509288092885092880987461881398861395885881395088088395886415398858815390289839088539289398143950880883950278486818892784889026878892894395883952098920989274681886108881038880886418810538888508884103888038881035288852888388053883883887468188613988139839864188150398885088814039880395289839840398803958839802674818815483888548887418815388858814538885306828880688838845885309809886174885483988785488871485398848588145398853902898398458853909882647885788874815888418815088858864788158887481588814850888485885027461881388861388388130588808835888641388388135028888508883588814305888088305278488784868828688528828805288288588435888350980985098867418815388858814538885308808838845885388874138881350888088358881430588808835027848892890289289052888588435888350980985098827468861881388864188138838841388813058880883088864781881785388878588741881088088140883058880884088038880261784858878488714853888488145388853088838848538886174884858848788174853888453888530888388748848538882648188748188148588488614888174884858878488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466560.mids PN4.CrossLeaf.Archive.CrossStrict2466560.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466560.numeric) 241 15) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2466816.mids PN4.CrossLeaf.Archive.CrossStrict2466816.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2466816.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467072.mids PN4.CrossLeaf.Archive.CrossStrict2467072.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467072.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467328.mids PN4.CrossLeaf.Archive.CrossStrict2467328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467328.numeric) 0 32))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 72 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5291
namespace PN4.BankArchive.Chunk5292
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5863347; DFS class starts [2467360, 434313, 30033]; lengths [135, 73, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(-2048,0),(0,2048),(-2368,-1184),(-2368,0)]
private def inputKey : Nat := 28948400186194540938704073253647615728611665233459096898184788083868897918976
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x1745309288094883098098593096828809682885430692478875885188847887198516988826848788684878588069247887851888478878158886288248788487883069259471981698895914796989478892695940889695904188948906925914798948959147989478896925947889591489489430692858868288069288688306925148888514884888682588508880692514888851488886825885887453098098309885930928809854309268868809288309269159896915989092169598916959894309809830928809288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467328.mids PN4.CrossLeaf.Archive.CrossStrict2467328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467328.numeric) 32 135)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 137 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5292
namespace PN4.BankArchive.Chunk5293
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5863763; DFS class starts [2467495, 434386, 30033]; lengths [187, 79, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,14336),(-10240,-7680),(-2048,0),(0,2048),(-1184,0),(-2368,-1184)]
private def inputKey : Nat := 26856453261984010673532980699075895465483577126910290533185192226506487644160
private noncomputable def shape : Shape := (BankGlue.unpackShape 531 0x143507924868188486818878248848688079248688486887828850792486818848681887824884880792486884868878288530792461959817909598795989461959817909398793989279460880188897946018880188890279461981309883889794619813790988388927946088038889794618801888930279654819884518885109388098188796548198845139888510939839813988276848865884850188887684886548884588501888802796548198841588815309888538887965481988415888153098885388827688658848501888876886588485188843509288092885097828809835092791489917948990921788917868895092179489917948990921788917889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467328.mids PN4.CrossLeaf.Archive.CrossStrict2467328.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467328.numeric) 167 89) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467584.mids PN4.CrossLeaf.Archive.CrossStrict2467584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467584.numeric) 0 98))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 210 79)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5293
namespace PN4.BankArchive.Chunk5294
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5864296; DFS class starts [2467682, 434465, 30033]; lengths [441, 64, 13]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(-2048,-1024),(0,2048),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626117121825678538056382740289093087092127439385359170945024
private noncomputable def shape : Shape := (BankGlue.unpackShape 1035 0x53027468188615098858810579388793885788857809809864158881503694886948288388069388850938868841503883880388850980981503478288a478288a34878a47882788a03468868a46882688a34868288482885093487884828809388746818861509885881057939839839588539839864150888588150396948a3980693988509398098415039839803988509809815039478289a39482a9039248a9392895093928909398274688608801888468018886015888801538838853888188746886018880139888640880158881884018880153983985398813988027468188613888130588808835888641388813506988850888358884130588808835888135024878848a284880284868828805288858835092880985098874681886138881305888088358886415888153069880883885309888413508885883588813504782882aa482880482688848288504828880883509288098509882748608803888468038886013888803158881883884786818867188105888088701888103588880388830264788578188874851088884518885103868838809818864788578188874851088884510888851039688398098108882648588748588485018888648588748588458850188880264857818887481588845188851308883881886485781888748158884158885130888388188264887488485018888648847887851888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467584.mids PN4.CrossLeaf.Archive.CrossStrict2467584.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467584.numeric) 98 158) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2467840.mids PN4.CrossLeaf.Archive.CrossStrict2467840.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2467840.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468096.mids PN4.CrossLeaf.Archive.CrossStrict2468096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468096.numeric) 0 27)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 289 64)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 337 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5294
namespace PN4.BankArchive.Chunk5295
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5865333; DFS class starts [2468123, 434529, 30046]; lengths [260, 186, 99]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-8960),(-1024,0),(0,1024),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626019042111085957480973599024514461887018110978550791159808
private noncomputable def shape : Shape := (BankGlue.unpackShape 1089 0x026741509378878809388509388388159093682886828859309809815403aa36288a6288a0a3aa40693aa68328828803aa63883aa540936828868288309691a9096921a9a43098098309682880968288741503aa378a78a0379a79a3784828878288509378488782880938788150a3aa03aa327688aa27689aa5093791a92791a91a9093278189178a9217889178a9145a0a32aa2aaa4509321a9a21a9a0932681891a92168891a95093aa3091a90921a9a61745093948289093985909396828954039a396289aa406939a3968289039a3968a745093980985909398540939268890939269a94093980939682891745039a3978a03979a39782895a039a392a945a0a392a9a745093928909392895093921a9909392178a994509392a9093921a9950939a09392a9260741588588159388598514368868836928a269869a4388369188692881438838848388741881598851483884881880741538838853888153279879a279879a32882885379288288388145320a80a82048880a832808828688532aa2aa320a80a82068880a8453288288382885312088a821881a83102888828874188153888588145388853883884588588601745398859398543928939269a94398398475885398857939289783981748598548398488478857988017439588539279a93927889453920a8939268895392a93920a897439588539289398453928939853921a893928917439839588453983985398398748398458853988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468096.mids PN4.CrossLeaf.Archive.CrossStrict2468096.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468096.numeric) 27 229) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468352.mids PN4.CrossLeaf.Archive.CrossStrict2468352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468352.numeric) 0 31))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 353 186)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 350 99)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5295
namespace PN4.BankArchive.Chunk5296
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5866422; DFS class starts [2468383, 434715, 30145]; lengths [442, 148, 80]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-8960,-7680),(-1024,0),(0,1024),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626019042111085957480980245265905434484640982133588449312768
private noncomputable def shape : Shape := (BankGlue.unpackShape 1339 0x02617435098098509883590968288590983540269aa268868a0a269aa4069288688069a6828854028698288026938869a286938840880288837450988590985409288092189169894098096887458859854098092884809817340579a279879a52878828850a279aa0279aa278683887688a4052882885885023798879a2879388028793882883450a2aa02aa26848a6488aa45023a8a2834888023886838828850a23a8a023a8a238836888734509788098509279189179a9092818945288852098098098345092148891a9092818950921a9a092168891a94520980980985209809138890928861743509809850988359096828859098534069a62882a4880a2aa40692886880692aa26938869834069288688069a68288408806928887435098858835909859853409682880921698918940980918934098096884809817435079a78482880792a878288507948288807988350a2aa02aa27688a7868a50279a79a27938879802793a879688288345a0a26488a6848aa4502a3a4882348a84838802683a86838828850a2a3a68802a6388a268388683887435097880985098835092179a9179890921898509128890983450921a91488909218985092a1a90921a9168894509128890985091238889091288926074138881359883598813548286984884858835488854888748138881358885388870431588818831528798288528881588588438831881880314528048882885203a880a828068884528885281882881458852882884588588314858848814888610745885938853468826988488348884785885798804785388853792887983885487984881074358883527988288588345204888088288520a80a82688088452888528828874838835488488488074388352888588345288852188828845885887483883588588)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468352.mids PN4.CrossLeaf.Archive.CrossStrict2468352.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468352.numeric) 31 225) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468608.mids PN4.CrossLeaf.Archive.CrossStrict2468608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468608.numeric) 0 217))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 539 148)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 449 80)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5296
namespace PN4.BankArchive.Chunk5297
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5867761; DFS class starts [2468825, 434863, 30225]; lengths [412, 58, 17]. -/
def input : Box := [(0,2048),(0,1280),(12288,14336),(-10240,-7680),(-1024,0),(1024,2048),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626117123322279050994759767614804274955608041445346867429376
private noncomputable def shape : Shape := (BankGlue.unpackShape 973 0x30265147868088768098680388847887688683881487884885174036886883880365288825a85a862882579885a836828868288403682588a62882588a368288682880365a8a6288a365882588a62882588a7409809368868843098098309685880968288174088038884068880683886887483884688388651476886808870986098039839847868873986809814878848851740396883980392685a893926889403962892a939682890396289a39268a9740980939289409398093928917408803983984039880398398748098409809826504788178884880885074188138881438838848388748814888017887887886501487884881880188850174839843983987488483981784887880178488788188026514783883786887883487884881488851743088830268868588288028883402868868288026858868a28688402888028828837480984098092887488480981374884808874884883784887886514783883780887884788378881488488517430888306825888288068883406828868288062882a5a826888406888068288288743883098834098092884809817483088834808848874838834888265014884881881885017483883488837887881788388107888038886510488804888188510748388348887880748838878810788807888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468608.mids PN4.CrossLeaf.Archive.CrossStrict2468608.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468608.numeric) 217 39) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2468864.mids PN4.CrossLeaf.Archive.CrossStrict2468864.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2468864.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469120.mids PN4.CrossLeaf.Archive.CrossStrict2469120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469120.numeric) 0 117)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 687 58)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block29 PN4.Local.CapBoxData.ok29 529 17)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5297
namespace PN4.BankArchive.Chunk5298
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5868734; DFS class starts [2469237, 434921, 30242]; lengths [59, 36, 0]. -/
def input : Box := [(0,2048),(1280,2560),(12288,14336),(-10240,-7680),(-2048,0),(0,2048),(-1184,0),(-1184,0)]
private def inputKey : Nat := 28948432107258471626117121825701374019466035647190019667638991601009042669568
private noncomputable def shape : Shape := (BankGlue.unpackShape 189 0x453092178486889147887868098909214878688914868788930926818916848890921688916889530921609788097889160948809784889092163098488097889160958809783889309216850988916588509889092168538889168509889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469120.mids PN4.CrossLeaf.Archive.CrossStrict2469120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469120.numeric) 117 59)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 745 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5298
namespace PN4.BankArchive.Chunk5299
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5868923; DFS class starts [2469296, 434957, 30242]; lengths [236, 198, 0]. -/
def input : Box := [(0,2048),(0,2560),(14336,16384),(-10240,-7680),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606648640982936462632269830346927046148096
private noncomputable def shape : Shape := (BankGlue.unpackShape 867 0x617453909289390985939092895439026948781889268488920396915947989594893969591889439028928939026951888926889745392893985939209895439209893920916989943928939092891743952079486887889027968892895392079416939868897946818899390279654819881485398848588926788781588894539207468188615888139839864188153983985398841398398139258893958864788781887481884188103988088939026485788874818841881539885889268485788895203961745398398593928954392088939206988943983928974539885939854392893920989439839817439258893925079880889392450483988088503968839806888974392588939250988939452098928952098920989396105748948398487885488805478879848854888017439839289395248892897483983954888174883987488588902396514788739839848788148885174398392893924889748398394881748398398748839892396510888851074883988078881088897439520989209893952091794899920918994539209148688993920918995239091609809788993909216858899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469120.mids PN4.CrossLeaf.Archive.CrossStrict2469120.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469120.numeric) 176 80) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469376.mids PN4.CrossLeaf.Archive.CrossStrict2469376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469376.numeric) 0 156))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 781 198)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5299
namespace PN4.BankArchive.Chunk5300
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5869790; DFS class starts [2469532, 435155, 30242]; lengths [291, 68, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-10240,-7680),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606648640982936462594490898483970018658304
private noncomputable def shape : Shape := (BankGlue.unpackShape 717 0x264710538885885088815032882883880388850328888088150793269059886905988269088690598879388073883688878850793288288793880738838878874103578885883880358858838810352790489879048982788788527908879048982878835885880352882885288288358858810453207848880487868882480788848068883268868826886885320678588748814888688061788488178488788687882067818874881886880615888178878868832680578888680518888268058886805888435885883528885880453281882883288288532106888810688882106888810688883218818828843588588538838861054739839289793926989478398397885478398397983948847395885039880885079392893980397883981074395289839527908892895439248068889392061881788868893942892688974398395883954828948874039588398039528983958804395289853921889392893954888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469376.mids PN4.CrossLeaf.Archive.CrossStrict2469376.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469376.numeric) 156 100) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469632.mids PN4.CrossLeaf.Archive.CrossStrict2469632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469632.numeric) 0 191))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 979 68)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5300
namespace PN4.BankArchive.Chunk5301
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5870507; DFS class starts [2469823, 435223, 30242]; lengths [277, 71, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-10240,-7680),(-2048,0),(2048,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867312664511673634207685883558239572941721346959367749632
private noncomputable def shape : Shape := (BankGlue.unpackShape 695 0x02651473883088873098098308808847838873883098814788788487881574306828880688830628827958879548882688687880628827958879588268868843062882578885788868288068257888578886828830628588251788788851748848878886288250888501888806288251388885178878886288251888518887438830880884308808830688806888574309809830928809288430928809830928809288743883098843883098865147398398739098390884783987398398147883984839815743902898390268798928943902685889289390268517888892688974398390883940880289857439289392098943909839092897439839839480982651478807888478807888148848815740880388804388328828838874808804888574088038880438838848874880488865104788398398048398813988150743983983948839788074883983985074839839488783980783988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469632.mids PN4.CrossLeaf.Archive.CrossStrict2469632.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469632.numeric) 191 65) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469888.mids PN4.CrossLeaf.Archive.CrossStrict2469888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469888.numeric) 0 212))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1047 71)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5301
namespace PN4.BankArchive.Chunk5302
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5871204; DFS class starts [2470100, 435294, 30242]; lengths [744, 193, 0]. -/
def input : Box := [(0,2048),(0,2560),(12288,16384),(-7680,-5120),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606661933465718407789736640794045200744448
private noncomputable def shape : Shape := (BankGlue.unpackShape 1873 0x2167435098098509883590928859098345026948388694878826886880692888502693147989598148986931598598148982693489869359880269588695886828845028880885026938869388288028887340527948879488287985288288502793418894897934681889489279348987934894890279638831888796588138882786887868840528828858850279388793188828798028798288345027483681888364818841881088868488746886388318886483188834188158884818827483884836888478688678878318880264887488348188864858874881488826878868487885023617485985408828088488748598548881740885280882884502888088520880882808874858845288852882881678588748848288678878488361748598540880884887485985488817408850880884503888088503288838803888748588450988509809861748858878817488458858874884882367480881048888748018880148848818867887801888361078588804888710488848810488804888610888718818802635178888588315748848878857888157888865314888818831574884887885788815788882653888351088881886538883510888818845023788837868882838802688688288502316878868818836178881788818823688836878880236888683188828688637450988590985409288092189189409809874588598540980984809873450980985092189179890928845098850928809834509214889148890928850921368788891638837888909216889168894509288098509281890928861745309809830988359092895909835402694878892688902691359859835988926959894028980269588928954028880269388698288408802888475328983885309809830988537909218997909837098098780981743502794889289028928950288802888350279416988992794688990279681388892687889502793888288027988288345026478878188748188418831588889264878878483889026488748814888926848895023617485985482894887488548881742892588945289289520889289748588458852898617858878817488485887848892631078880588818831078488807888108808890265138888135784888588537888892658851388889450268378886882688802688828850236188178881883982368188839802683188868826888743520989098509883520918990928950928809834509216889909289509216830988990921899450928809850928809288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2469888.mids PN4.CrossLeaf.Archive.CrossStrict2469888.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2469888.numeric) 212 44) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470144.mids PN4.CrossLeaf.Archive.CrossStrict2470144.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470144.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470400.mids PN4.CrossLeaf.Archive.CrossStrict2470400.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470400.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470656.mids PN4.CrossLeaf.Archive.CrossStrict2470656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470656.numeric) 0 188))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1118 193)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5302
namespace PN4.BankArchive.Chunk5303
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5873077; DFS class starts [2470844, 435487, 30242]; lengths [185, 19, 0]. -/
def input : Box := [(2048,4096),(0,2560),(12288,16384),(-7680,-5120),(-2048,0),(0,2048),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287671150242125486606661933465718407789736640794045334964224
private noncomputable def shape : Shape := (BankGlue.unpackShape 407 0x26147358883508885883579028887808875985088847388538885379088798307888874130588808830888310528828858805288881058880588813045284882885230688880368888268868845885880458852888485883045288852818828854888405888058886147538885308880885307928979879088037888388547803888037987983884788038881743058880883052892895880588830542688920683888942892895488488045885288854888740358888035289858858803542892894885488488534888388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470656.mids PN4.CrossLeaf.Archive.CrossStrict2470656.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470656.numeric) 188 68) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470912.mids PN4.CrossLeaf.Archive.CrossStrict2470912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470912.numeric) 0 117))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1311 19)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5303
namespace PN4.BankArchive.Chunk5304
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5873484; DFS class starts [2471029, 435506, 30242]; lengths [216, 14, 0]. -/
def input : Box := [(0,4096),(0,2560),(12288,16384),(-7680,-5120),(-2048,0),(2048,4096),(-2368,0),(-2368,0)]
private def inputKey : Nat := 28948400186681610287867312664511673634220978366340184768187463657034684055552
private noncomputable def shape : Shape := (BankGlue.unpackShape 459 0x026154783883780887884878854788378884881745308808838853026886882880288830888534026886886880268538886851888268868840288802888340880884885374809840980987488480987483883488861547838873883088847887885478873883884881574308808830268892890883402688928902685889289402888028887438830888340880884808857438830988340980984809874838834884882615478807888488548388817458853888530488804888038885748388308887838861547880788848854888157480388803488838870880388857480880388807888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2470912.mids PN4.CrossLeaf.Archive.CrossStrict2470912.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2470912.numeric) 117 139) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471168.mids PN4.CrossLeaf.Archive.CrossStrict2471168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471168.numeric) 0 77))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1330 14)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5304
namespace PN4.BankArchive.Chunk5305
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5873943; DFS class starts [2471245, 435520, 30242]; lengths [178, 147, 0]. -/
def input : Box := [(0,4096),(2560,5120),(12288,16384),(-10240,-5120),(-4096,0),(0,4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610975366504204544857998724899775512249279331984703724994560
private noncomputable def shape : Shape := (BankGlue.unpackShape 649 0x6473520980982098098520980982098098352096914889096918920980985209691890969820980985793209691594899091695948990921695989169598937209698098209695880969872096980980926986987435209794880979189209788098520948809481892098098352097914688990917943989920917968488909168794889520917948990917946889920914868890916879893450921748688648848098916487887488480989092618917848891687889509216475885098850979809874098093880943885889164739858850939809874398390980939588909216548885748809878891654888574880987889450921648788784838891648878485889092168488916848895092164578885379883887438835888350980985488891645788853098887458850988540980980989092165885378888916588578889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471168.mids PN4.CrossLeaf.Archive.CrossStrict2471168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471168.numeric) 77 178)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1344 147)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5305
namespace PN4.BankArchive.Chunk5306
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5874593; DFS class starts [2471423, 435667, 30242]; lengths [367, 51, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,12288),(-10240,-5120),(-4096,0),(0,4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610975366504204544857998724899770560413564326726694957240320
private noncomputable def shape : Shape := (BankGlue.unpackShape 835 0x3741650288288088052882885288865208808828850288288028881659028828805279489794892794887948688528798288659208808805279489794892488487885279838828861450286982880288850269489694598921883880286982884502848828820880885026948969148982489388208808814052784887488480688826886878488528828805274806888064884839848807468863881886485881488488748868488265887848865488870488805188885278807888278838840527884878188284885288288052178488788107488688788048882681881680886885248838828388641750298298288502869828802888572098088208808872882808817590298298502691886959821886980286982885790218816988285987209808820880887410528828852888502882880288810257987985794897968852879828850248948923883880284882881405278878486882868488528828805237868878874038880368888630188880318888268388658817885885278878828688450284818828802882885023188816588388688281880218816888288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471168.mids PN4.CrossLeaf.Archive.CrossStrict2471168.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471168.numeric) 255 1) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471424.mids PN4.CrossLeaf.Archive.CrossStrict2471424.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471424.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471680.mids PN4.CrossLeaf.Archive.CrossStrict2471680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471680.numeric) 0 110)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1491 51)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5306
namespace PN4.BankArchive.Chunk5307
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5875428; DFS class starts [2471790, 435718, 30242]; lengths [535, 75, 0]. -/
def input : Box := [(4096,8192),(0,5120),(12288,16384),(-10240,-5120),(-4096,0),(0,4096),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887610975366504204544857998724899775512249279331973708877156352
private noncomputable def shape : Shape := (BankGlue.unpackShape 1219 0x1634750288288088502694886948828802888579026959489695918823886987028828802698698288475208808828850269488694882882088088579026959188691598598269388693887206988088026986982883740527987948828852882880527943889793948927968388397968852388398288045274838864808848018887483986481881480884882648878488618817888520614788388348848871488388134884883488836488788168868806139548883958813978588397883916886882650188880137885885388838865188810398805888452388398288523078880188839018882388398745027984879828802848828850279489794188927983880279684886488791882388388450247868876886818864818874881488488248388348848802648848188618817888268868850261047885884885048888017488388748838817888615048880885048880881074885388878807488588388230880883188188026158881058885886158881507888850888268188188364572088088206888088728828857920169598698388016988827088088708808874502882880288850279148981793983982388802178881882884052148788488148688821688818852882885021064887838838830886881639803978886839821388818802168088688168882886457208808820880887288208885792016986981880169881887208808820880887452088048882088088502148948914894892388388201488880168888540214868881684888218818802165880588868588165880578888683882138881388840218818828802168881688821888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471680.mids PN4.CrossLeaf.Archive.CrossStrict2471680.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471680.numeric) 110 146) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2471936.mids PN4.CrossLeaf.Archive.CrossStrict2471936.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2471936.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472192.mids PN4.CrossLeaf.Archive.CrossStrict2472192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472192.numeric) 0 133)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1542 75)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5307
namespace PN4.BankArchive.Chunk5308
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5876648; DFS class starts [2472325, 435793, 30242]; lengths [619, 120, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,16384),(-10240,-5120),(-4096,0),(4096,8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611367691348976918913116814701019066130623113973772983484416
private noncomputable def shape : Shape := (BankGlue.unpackShape 1477 0x2613754098092884288288540288802882884088088745098288509298298540288802882884088088357428828098428828874828848854729828870929809847887098098137450286882880288288502681798861987915888268798687948802688688286885402681788868178588788268788687818802618815783988539886518881574883887885783888268158886588517887881884026886882880268868188286887450286882880288288520681886880619817988687948820688806818868854026818868178882688681882068138886818806188153788885388861881578885884028688286882068880681886883745092880985092868820980985409286882096880968189409820980987452098098288520980918909288542098098209809189409820980986135740982098098402882880288288748288428828854709802882887092880286982887428828840882088088354728828872098098209809847887288288475288852888572098098209809872882881374502687986879826886880288288502619879154888588619817954888795882648879188687918802681886818826886885402618817854888788618817854888788268781886817888026518885174838834888748838817888651398881574839839488398574883983982651888517808878818865881539885398840268188681882688802681886818826818868874502687986879826886880288288502619817948879861981795887982648879188618817988026818868188268188688540261881785887886188178588788268178886817888026158881574883883885788861538885881574883883885788826188157888548886188150788885884026818868188268868802681886818826818868188374520980982885209681890918920980985409268868809268158896818940928820980987452098098209885209189091892098098450926888092885092168896818909288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472192.mids PN4.CrossLeaf.Archive.CrossStrict2472192.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472192.numeric) 133 123) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472448.mids PN4.CrossLeaf.Archive.CrossStrict2472448.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472448.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472704.mids PN4.CrossLeaf.Archive.CrossStrict2472704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472704.numeric) 0 240)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1617 120)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5308
namespace PN4.BankArchive.Chunk5309
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5878125; DFS class starts [2472944, 435913, 30242]; lengths [356, 1, 0]. -/
def input : Box := [(4096,8192),(0,5120),(8192,16384),(-10240,-5120),(-4096,0),(4096,8192),(-4736,0),(-4736,0)]
private def inputKey : Nat := 28948336345527887611367691348976918913116814701019066130623113973773251923968
private noncomputable def shape : Shape := (BankGlue.unpackShape 713 0x23614758850888570880887088088457828878857288288788714502888088502868828802888450880885028828802888145028688288028885026886838828802882884502888088502868828802888614752882885088288572808802888728828845728828878857209882088088728828817450288802888502868828802882884502868828802882885026886818828802868828847502888088502888088750288288028828850288288028828863154782887288288478878288547882788788478828814752888528828857208882088088728828845782887885728820888728828813745028880885026878868828802888504268868826818868188428828804288288482887450288288028885026878868828820880885402688688288026818868188268884028828802688828837450882885028828828854028880268882884088208884752882885028828808875208808820888502882882088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472704.mids PN4.CrossLeaf.Archive.CrossStrict2472704.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472704.numeric) 240 16) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2472960.mids PN4.CrossLeaf.Archive.CrossStrict2472960.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2472960.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473216.mids PN4.CrossLeaf.Archive.CrossStrict2473216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473216.numeric) 0 84)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1737 1)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5309
namespace PN4.BankArchive.Chunk5310
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5878842; DFS class starts [2473300, 435914, 30242]; lengths [590, 170, 0]. -/
def input : Box := [(0,4096),(0,5120),(8192,12288),(-10240,-5120),(-8192,-4096),(0,4096),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731421311931010615113827798802640337800303352364473463586439168
private noncomputable def shape : Shape := (BankGlue.unpackShape 1519 0x6135740269869788288026957888695781981882698694880942869826958869508887042882698698482880942882885740286982880269388691488828694880942969829695887402888028828809482983574092880926986880942882698698740980928809482885740928809288094288291897409809809488135740267839874883908867818874818814808848388268088678878088026174839839857888139748808839785886741881538885881458853888548388817438830588805888430880883502988088502888088743883588588435888530980983882605788880483984886478805788880478188178588788481880426195398810939853909809861957898174098095889754838809892619539881392909839529886195348098098388153094789297890947992893094878909488530948789094879930980984206858868860518888017895881882650398880391883986501388881880153488488388538881588588074268188618817887882615888139588539886154888815478873883884838854838884261981098588619815098850988261981539885398865198815309809838853098887428688268018886810488808842688680882685088868510888874052678878388678188718813888268188681885268868788286885026318883178878818861748388348883788813748088480588874884883748848588487882368088864831888348188481880268138886188135488848835888268868148885042631988310980981886319819831709897891098098236198128098588619818861935098883150928489098509809815098098509884206888608830188882368088188613883883105888088188042681886813888261981388861981530988853888428688268188681588835740926886818909216809891648848098909421688916809892168398916588098909742882688681894288218968189574092868809218916889094218916889213889168388970942882818909428828189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473216.mids PN4.CrossLeaf.Archive.CrossStrict2473216.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473216.numeric) 84 172) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473472.mids PN4.CrossLeaf.Archive.CrossStrict2473472.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473472.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473728.mids PN4.CrossLeaf.Archive.CrossStrict2473728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473728.numeric) 0 162)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1738 170)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5310
namespace PN4.BankArchive.Chunk5311
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5880362; DFS class starts [2473890, 436084, 30242]; lengths [101, 49, 0]. -/
def input : Box := [(0,4096),(0,5120),(12288,16384),(-10240,-5120),(-8192,-4096),(0,4096),(-4736,-2368),(0,4736)]
private def inputKey : Nat := 37316251725651592723377777033659372071724851141392972506612290441375129812992
private noncomputable def shape : Shape := (BankGlue.unpackShape 299 0x15374026978869828802694788157898588691485789848826948588694818809426986982695188869188470269869828809269887026914858848869148588488269488691880926918869188374028880269869828809428828847028880980726986989728828853472098098092887209688098092698847092880928809728821898347098098709288092884097887098098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473728.mids PN4.CrossLeaf.Archive.CrossStrict2473728.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473728.numeric) 162 94) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2473984.mids PN4.CrossLeaf.Archive.CrossStrict2473984.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2473984.numeric) 0 7))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00212.records PN4.Certificate.Domain.DomainBlock00212.all_ok 1908 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk5311
