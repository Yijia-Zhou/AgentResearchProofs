import CrossFrames2166784
import CrossFrames2168832
import CrossFrames2170880
import CrossFrames2172928
import CrossFrames2174976
import CrossFrames2177024
import DomainBlock00185
import DomainBlock00186
import DomainBlock00187
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData027
namespace PN4.BankArchive.Chunk4640
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5153627; DFS class starts [2167907, 380908, 28022]; lengths [33, 21, 0]. -/
def input : Box := [(8192,10240),(7680,10240),(0,2048),(0,2560),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687107683053984593278709218858507259895808
private noncomputable def shape : Shape := (BankGlue.unpackShape 107 0x37160942588825885880924583885189189458858788916092948809245885884889761094858891094298529829896129891092989)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2167808.mids PN4.CrossLeaf.Archive.CrossStrict2167808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2167808.numeric) 99 33)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00185.records PN4.Certificate.Domain.DomainBlock00185.all_ok 2028 20) (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 0 1))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4640
namespace PN4.BankArchive.Chunk4641
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5153735; DFS class starts [2167940, 380929, 28022]; lengths [684, 261, 20]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(0,1280),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687101036914005668699344699823205992392704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1929 0x7610425388369885838825369883691809789698538836978884253691888369487188969788538837688882536915887588969788369170858997048945899969718818853687888376918208886986978824095369487896983694789709189969788509369758109899697588809369710942989996973109899298409537888376848886885093768258888688093769210948991896921898697288810245318788188310878870948848868788531087880976888187883108768880976488248886828816808876809488688457887388857318888731809288186883288824537148688486858818486886788718883741688680881608808288608288028825888418688168862982088876481884188180829864884818853175688608808288586808875680886084880288248848856886088208886718588188715885808488185829831760488458858288024888245885818848588602982980288248588488760428858288425838858852388823a8369880245885808a4858824531888aa45871888571888a62908488204858845878957897a90488485886710858804884588583891088298710588458858298042985829842958829583891082982908488457348188688388734821868884868832488885731258882586888681883218888732160880848860848588048848588108868088621808882108808488188321688680888268188824095374685886581895810989468865829858218986748887485818948588347609189109288962982189876091258889092158483889158896291892091588909189764810989418909129896482984829809537561098909128896109248848890921458858388914889562982098862918920914889091897651891098951098910929896582985298291893760914253883a85836888253a8a5368883a69890921a9145738887aa57aaa9629091485899209145738897a957a9a9091458858789976109429853893298990912945838953893a9962910989291094889409573248688868288328887342688826098091896884688682189832486888288095732568860918909189586886288258189832586888288732609145885889091458858728889609189091892610989091485889618918932610989091896882681898629140858805895894095885098921405789738895734888973482984889057388973180981889573158829868897329186986188298940957348298897342982984868895097329588682989097329691098962982918991405885878805885788723888940958788509788097238889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2167808.mids PN4.CrossLeaf.Archive.CrossStrict2167808.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2167808.numeric) 132 124) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168064.mids PN4.CrossLeaf.Archive.CrossStrict2168064.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168064.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168320.mids PN4.CrossLeaf.Archive.CrossStrict2168320.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168320.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168576.mids PN4.CrossLeaf.Archive.CrossStrict2168576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168576.numeric) 0 48))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1 261)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 374 20)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4641
namespace PN4.BankArchive.Chunk4642
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5155664; DFS class starts [2168624, 381190, 28042]; lengths [51, 36, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(1280,2560),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687107683155396641296967570978243650545664
private noncomputable def shape : Shape := (BankGlue.unpackShape 173 0x76145088082985082980298298429580982950980938914029588295389378890529829378892953768889376829889294095378893768889509376888909376829868896129488294858912940885808829458858098)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168576.mids PN4.CrossLeaf.Archive.CrossStrict2168576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168576.numeric) 48 51)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 262 36)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4642
namespace PN4.BankArchive.Chunk4643
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5155837; DFS class starts [2168675, 381226, 28042]; lengths [232, 38, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(2048,4096),(0,2560),(-4096,0),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079834902736520219118758558620627901206403208994816
private noncomputable def shape : Shape := (BankGlue.unpackShape 539 0x40573168896818931898731684889618918932189868857316848864884828861881848832188868873462882188826180981088095886818864818841882180988324868188868288507316828896189189321898688732615808858098158084885809488618818861288288215808858488188326188581888682880731620948882094880989612889120948889321688918961892189873261408588058858738884095885098097388814058858788058788572888723888840957887288850972388880972368888861480884858814088088409858862148588458858818821408588058858788409588509809788148848588326148848589148088485886188188261881488488688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168576.mids PN4.CrossLeaf.Archive.CrossStrict2168576.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168576.numeric) 99 157) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168832.mids PN4.CrossLeaf.Archive.CrossStrict2168832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168832.numeric) 0 75))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 298 38)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4643
namespace PN4.BankArchive.Chunk4644
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5156376; DFS class starts [2168907, 381264, 28042]; lengths [101, 94, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(0,2560),(-4096,0),(-4096,0),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439233634639937425811081335782003563943521378875579627198242816
private noncomputable def shape : Shape := (BankGlue.unpackShape 389 0x16924053789837188978953718488978937148848298976818890537186989789371082982989718688953716929829698976818893712969829694899761829812982989405885789738890578973889573889732188889629450980978950938892450371899789371482982989768890731298918997329486986488298950371298997189937296958897629829890371296989971682989937296914894899762982918894507897388907388973889507388973889073218988973268882889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168832.mids PN4.CrossLeaf.Archive.CrossStrict2168832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168832.numeric) 75 101)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 336 94)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4644
namespace PN4.BankArchive.Chunk4645
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5156765; DFS class starts [2169008, 381358, 28042]; lengths [92, 57, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(0,4096),(2560,5120),(-4096,0),(-4096,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919606165934085018863639313587896140548982636353444405248
private noncomputable def shape : Shape := (BankGlue.unpackShape 297 0x761542908829088429088290838942950880885290882903893698914502938929378892907389837684888950293788929376818889290736818893893761881298298688942950378893768889073688938937684818889529037681898937681888929073618912989936889376188291886829896142958829589294088589129458088508808789294508808850880789789)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2168832.mids PN4.CrossLeaf.Archive.CrossStrict2168832.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2168832.numeric) 176 80) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169088.mids PN4.CrossLeaf.Archive.CrossStrict2169088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169088.numeric) 0 12))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 430 57)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4645
namespace PN4.BankArchive.Chunk4646
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5157065; DFS class starts [2169100, 381415, 28042]; lengths [227, 180, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(0,2560),(-4096,0),(-4096,0),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378630532203707219112217296913464054705620016197562515096367104
private noncomputable def shape : Shape := (BankGlue.unpackShape 813 0x142503697188969788369758188969788036971482984829896974888369714858848582989697488850376988837698880376948188698769883769481886987698852036975188148848896975888369571889714880899697588803769185886986978837695828869288769882036971458995429899969715895891829836971548995408999969715895891848903769124898248948969218887692188869837692148958918589692188876921888698254036975188481889697883697584818996978803697518298142982982948896975818858836975189102989996975818958840369741298812958829588969748188488369741298915089298996974818948803697154298992945398999697135899358992918836971504298999996971358999129895043769482886987883769258188588692887695888437695882887883769582189869288769588840376948218886928876988376924818918969288769189803769214589945899148948969218489876921888698376921508999158996921589987691288969288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169088.mids PN4.CrossLeaf.Archive.CrossStrict2169088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169088.numeric) 12 227)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 487 180)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4646
namespace PN4.BankArchive.Chunk4647
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5157880; DFS class starts [2169327, 381595, 28042]; lengths [286, 28, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(0,2560),(-4096,-2048),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079789230810353628402564693431825864912146572275712
private noncomputable def shape : Shape := (BankGlue.unpackShape 627 0x250376148848588148582884588582884186881688586887618814884858868481883765488481885481884188128828854868841886188288765848858481886858488037146288258886258858825088088588462588825888625088088580882503883880348188834878885088088412698862982881629825888629825088088588764188158858298412982981295882958088648188418812982983746128825888125888258886125885882508908958089125088088588250388903488895089089412698826988162982588862982580895887641881588588415885881582985298298648188418812982985073418818688684883248888734288582688868588328880734182881268882685886886481884818288324818886848873421888216886858818864818848218883248188824888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169088.mids PN4.CrossLeaf.Archive.CrossStrict2169088.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169088.numeric) 239 17) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169344.mids PN4.CrossLeaf.Archive.CrossStrict2169344.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169344.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169600.mids PN4.CrossLeaf.Archive.CrossStrict2169600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169600.numeric) 0 13)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 667 28)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4647
namespace PN4.BankArchive.Chunk4648
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5158509; DFS class starts [2169613, 381623, 28042]; lengths [147, 26, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(0,2560),(-2048,0),(-4096,-2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192447107650604069659548638153362816300257675408582817902592
private noncomputable def shape : Shape := (BankGlue.unpackShape 345 0x037651848814288288420888208808815482882408808848854288288240388388035818883587888408807887885618298128828816298248886298240880884887651881488488518488142982984298298658188518814882983765148808914288288042882889512488820890891240880884808824038890358889408908956188218886129829821488480891848876518814884885148808914829842980298965818851881298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169600.mids PN4.CrossLeaf.Archive.CrossStrict2169600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169600.numeric) 13 147)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 695 26)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4648
namespace PN4.BankArchive.Chunk4649
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5158854; DFS class starts [2169760, 381649, 28042]; lengths [763, 171, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(0,2560),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687107683053984593278708498271572166995968
private noncomputable def shape : Shape := (BankGlue.unpackShape 1867 0x0371642508808388580885208388088203883188808388245038838801838818378885018388183788801388376888788138837688878845088087885087880187887183888642503698836988036918789698369187898508803788837888520369185888369185888036888368882036917897589969187883691789748996978803769188869836971888698245031788748588876888371848588188768880317488874688628828848688718684881848831748688488746886288288486887168868488186885031758887568864882885868288168867887588831758688588756886488288586828876188185848818688013760882088868288768088688376425888058825888240858805885884088085886294882408808588488764858842982958862982983176488248848862982887642588825818858824581808851808818088458858180886294882458858789488176848868876485884298295886298298450738887388807183488838873184881883885073182588818688388731825888185883880713288832648848868868288318268882188873126888264884886881688682488832186888218881629458858924508808850880718897388945885808862945808850889245073889738890731888973188895073185888973185888907312982981868897312982981868894578808857088807388972889761458298529829845298298529829308891452982908852908829083894529088290389378895290378893788929037688893768889614298298294881294858829458858789376154208882088088420880882036988388038885420388908920369581888903788894203691878989037888920369178970899697889036971888698912540388803187888388403187888388031876888187883189189540880788840788807183888788254037185885887688890371588586828858186887685818858688940371488486828818486887681848868890317648825888682887604288588920584889058896298205889588761858814880584889168868298954073888907325888588388940731828848838890731288268588818268883218882889162945885892540880884088073889789548848088629548089408992540789907358889940734888990731298298186889954808940890789976145829850882985408902989402989290891542982908842908829088542908929038994290389929037688899614588298295881295848829548848089)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169600.mids PN4.CrossLeaf.Archive.CrossStrict2169600.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169600.numeric) 160 96) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2169856.mids PN4.CrossLeaf.Archive.CrossStrict2169856.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2169856.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170112.mids PN4.CrossLeaf.Archive.CrossStrict2170112.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170112.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170368.mids PN4.CrossLeaf.Archive.CrossStrict2170368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170368.numeric) 0 155))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 721 171)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4649
namespace PN4.BankArchive.Chunk4650
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5160721; DFS class starts [2170523, 381820, 28042]; lengths [207, 10, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(2048,4096),(0,2560),(-2048,0),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079834903433418506572840531793618376639729278939136
private noncomputable def shape : Shape := (BankGlue.unpackShape 433 0x5073165828825888265848858488688658188158858288325818882688873562882188826188180896818865828852882188832586888258880731264588580884588580886488488264580885088078878845088088508807218888723888864858848588612488824858881245885884882458088508808848832164884886488485881868826188184886887321654884885488480886548089408908954089089408907288891658858865848858488621588584881882154884885488408908915885883216588588658858488186882618818588688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170368.mids PN4.CrossLeaf.Archive.CrossStrict2170368.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170368.numeric) 155 101) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170624.mids PN4.CrossLeaf.Archive.CrossStrict2170624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170624.numeric) 0 106))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 892 10)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4650
namespace PN4.BankArchive.Chunk4651
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5161156; DFS class starts [2170730, 381830, 28042]; lengths [298, 74, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(0,2560),(-4096,0),(-4096,-2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192447107650604068962650350699280843127267199975257016397824
private noncomputable def shape : Shape := (BankGlue.unpackShape 743 0x40376458188518812882884581885182881208882088088451886818856828861829821881887648581884581885188129829864858848581883756481894818946288288612889210899189524869884269882691896887658488548848108995688684829803756148288248808812480884882480884808861423088808823088808824038838803698835888408803883881240358788835878880358768818858687883587688688587884078878807583888758388824035878858858378880538837688688768885388376828868876888407887880758388875838885629188214884881886291488488214088073889738894078978907388973889148788480887651881482982938951482982908814293892908829408808865298298529829184883756102889912048890899601248388488992014358883587688858899104875888995629821089918962910899210487899910899765189104889951089910294889965812989529829189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170624.mids PN4.CrossLeaf.Archive.CrossStrict2170624.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170624.numeric) 106 150) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170880.mids PN4.CrossLeaf.Archive.CrossStrict2170880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170880.numeric) 0 148))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 902 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4651
namespace PN4.BankArchive.Chunk4652
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5161900; DFS class starts [2171028, 381904, 28042]; lengths [207, 65, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(0,2560),(-4096,-2048),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072944584064042804883708754954695638993882117599232
private noncomputable def shape : Shape := (BankGlue.unpackShape 543 0x037461258882588812580885882580885886125088034888369885088088253088830488698088508803883881250348788834878880438837188876888438837688878850788788074838887488825048378884837888043883768288688768884388376882887688850788788074838887483888462982158858818862915885882150880738897895078978970388388915885887641881582982958841298298129580882953893088964188298418298291883746215889189215808991588962150890388991508908992501348889901438837688878899150890788994269158896818926951089910789996158891588976418915829894158298951298912908996418912989429829189)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2170880.mids PN4.CrossLeaf.Archive.CrossStrict2170880.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2170880.numeric) 148 108) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171136.mids PN4.CrossLeaf.Archive.CrossStrict2171136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171136.numeric) 0 99))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 976 65)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4652
namespace PN4.BankArchive.Chunk4653
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5162447; DFS class starts [2171235, 381969, 28042]; lengths [202, 126, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(0,1280),(-2048,0),(-2048,0),(-2368,-1184),(0,1184)]
private def inputKey : Nat := 31040410952045855797449568843632770286324320230630046036701178441324476526592
private noncomputable def shape : Shape := (BankGlue.unpackShape 655 0x1425306948789697588906988306947188971858298969748185889069748886978850378883788803768482888688376848288868825306957897184889695789718488906978869587883069715489945298999697145899542989990697138935899183896971389358991885306875828887685828880688688307692148948918869218887692148948918869218880697218888697288824530697485889697584889069869830694718897129829896974298295818996907488874888530697518814829829896957298972918990697588869758883069741529892958999697529148999969073694188993298973695189993298945037688883769888307684828868876824888688068788687885037682588868868788376858288688687883076924158958994896924898769215489991896921898069723888869723189888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171136.mids PN4.CrossLeaf.Archive.CrossStrict2171136.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171136.numeric) 99 157) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171392.mids PN4.CrossLeaf.Archive.CrossStrict2171392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171392.numeric) 0 45))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1041 126)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4653
namespace PN4.BankArchive.Chunk4654
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5163104; DFS class starts [2171437, 382095, 28042]; lengths [618, 144, 87]. -/
def input : Box := [(12288,14336),(7680,8960),(0,1024),(0,1280),(-2048,0),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529940665545935973057980734578077918658047439302656
private noncomputable def shape : Shape := (BankGlue.unpackShape 1697 0x4503745868856886188182884188518818688764884858188684858837548688468861881828845885818688765885848188684858803741682886288258881625885882508808858862508808388580882504884838804838848a508808487884168868288162982588862982508808789588764188185829841829812982958088648188418812982983746182881288258886125885882538830888583881250880885882504838848388048a48a50880487888412882698816298258886298257897088958876481858841829812982958389648188418812982985037561848812882488816428828824088088480886420888208388088240588583880583a858a40880588587885168868288162982488862948824088087894886758184885818875184881482984298293895188129829835761828812882488861882188876142882882408808848088124088088480882405838858388058a58a408805878858861298298214884088078981848876581848851829814829829483896581885188129829803716425088038836988508808852083880838820318883a8038831888245018388183a8018aa5018aaa450878801881878850188187a8018aa6425036988369a803a698a5038836888036888368a85203a698a03687888368a6882a03a69aa2a45073188887a3880aa50aaa162945885892450880871889508718890718897a945885088088629458088508892450738897a907a9a507a9aa4570888708885708887a9761458298532989329894532989329895329893290889142958088295088083894295083890378893a92950378893a903a9a61298294881294858829458858738993761425308883088698508830888523088698088230a69a690883069886908854230a69869088038838820aa03a8368a8423a69a30a68a0882a3a0aa12450183a8318880a1388a50a1388aa450880718887188850718a8718880a7a1882a5407a28873a88aa16294588589245708897038889507388978970aa9458858708892695407a9738890aa47a9a64587388857088895470888708884708887a9761458389532989329894532989329895329893296908891429583088952930889293088952943088930a788942930a7889293a9612982934889129485882954884873899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171392.mids PN4.CrossLeaf.Archive.CrossStrict2171392.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171392.numeric) 45 211) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171648.mids PN4.CrossLeaf.Archive.CrossStrict2171648.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171648.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171904.mids PN4.CrossLeaf.Archive.CrossStrict2171904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171904.numeric) 0 151)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1167 144)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 394 87)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4654
namespace PN4.BankArchive.Chunk4655
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5164801; DFS class starts [2172055, 382239, 28129]; lengths [276, 0, 4]. -/
def input : Box := [(12288,14336),(7680,8960),(1024,2048),(0,1280),(-2048,0),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529940665545935973057981972537006669969800919281664
private noncomputable def shape : Shape := (BankGlue.unpackShape 559 0x450734825818886848832888732485888485883880734218882168868588188468862882188832481888248887342188821688685881884288682188832481888248885073251881688648848858188658288258188832581888268887325688168868488581885688268188832581888258880732164588580884588580886450880885088078873888450880878850788788072a887a816488488648588485886214884858818821458858845808850880878818488321684886488487588818826188187888732164588587884588587088865480884708887038888540887088847088870a2a82088816488588658858488261488485881485885487884788730888861881858832168588658858788188268187888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2171904.mids PN4.CrossLeaf.Archive.CrossStrict2171904.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2171904.numeric) 151 105) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172160.mids PN4.CrossLeaf.Archive.CrossStrict2172160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172160.numeric) 0 171))
private noncomputable def domainPart : Key.Checked := Key.empty
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 481 4)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4655
namespace PN4.BankArchive.Chunk4656
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5165361; DFS class starts [2172331, 382239, 28133]; lengths [421, 210, 117]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(0,1280),(-2048,0),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529940665545935973057980734578078278951515187081216
private noncomputable def shape : Shape := (BankGlue.unpackShape 1495 0x450374586818856818861288288210880881884586885688629821888764858845885812982986488485829837548682884682886218982108991895482884288269189688765848858482986858482980347621588818821588588158858862982188876215083880388348a8508803883a815088083885088083882150483a848a0aa5048a48a0aa1504884878804878848a5048848788048a48a629158858821508807897a957088907897a91588758887641881329893298942918829153890885830889648298429829188374625818958825189189581896251038899130488908995108991038899251048a9910a99510488991048a99426958189688269510899107a999658189518918976438932958894295882951891308999648298429829588503756148828821488488148886214088308698698430888308a69814088083884388308882410583a858a058a58a10aa508aa4107885878807885878810758a858a07588858a5629821888629148848824108870889170388a9708a914884887651883148298298952918829143893088948378896582985298291883576218918921488914889629821898762410899103588899140890899241058a9910a9941058788991058a99269410899107a999614889418918976529832918995291892914808996582985298291890376245103a698a30aa69a1aa51aaa41503687888368a803a688a53068aa6808830aa68a5103a688a30aa68a1aa2a4150aaaaa26941507a9aa57a9a51aaa641578870888578873888517308888738889415708887a85708887a8517a87a81aa763294158688588516888169a69a92941530788a930aa9530788a93a95130aa93a91aa62934188589929415878875888571888713a9389937625410a991a9a5410368a89910a99410a991a92a5410a99aa2695410a991a9a651478870898941738889954170898917a89417a891a97632951486889416889169a992954130a99913a99413a991a962935189489929514878894178897138999)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172160.mids PN4.CrossLeaf.Archive.CrossStrict2172160.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172160.numeric) 171 85) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172416.mids PN4.CrossLeaf.Archive.CrossStrict2172416.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172416.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172672.mids PN4.CrossLeaf.Archive.CrossStrict2172672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172672.numeric) 0 80)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1311 210)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 485 117)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4656
namespace PN4.BankArchive.Chunk4657
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5166856; DFS class starts [2172752, 382449, 28250]; lengths [307, 50, 13]. -/
def input : Box := [(12288,14336),(8960,10240),(1024,2048),(0,1280),(-2048,0),(-2048,0),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578505100529940665545935973057981972537007030263268667060224
private noncomputable def shape : Shape := (BankGlue.unpackShape 739 0x54073248586888682488832888732584868882586888328880732568861488488148788488586886258882581488883258688826888732568189614889418910899586882568868189586883258688825888407324688615885881580885884868864828824815888832486888268887324688651891895189189486882648848581896882348688688388703264150880878857887088851087887308888107388873a887308a0883884157088870288a08857088870288a2885170288a08870288a28817a0887a2a8641885818841788857887188826413888538831888415788708885873888517388873888173088887308888648847188858788326514089078899417089891073a8899541078899107a8994170a9089917a08996518941891895481894189189265189148895148708989417388891730898896189518948189032674188589488741885818848868826788748588883267518948918975481894818958868826718987584888688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172672.mids PN4.CrossLeaf.Archive.CrossStrict2172672.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172672.numeric) 80 176) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172928.mids PN4.CrossLeaf.Archive.CrossStrict2172928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172928.numeric) 0 131))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1521 50)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block27 PN4.Local.CapBoxData.ok27 602 13)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4657
namespace PN4.BankArchive.Chunk4658
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5167595; DFS class starts [2173059, 382499, 28263]; lengths [135, 73, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(0,1280),(-2048,0),(-2048,0),(-2368,0),(1184,2368)]
private def inputKey : Nat := 33132389797807386099000786958736119718343754500384664987382517449880661684224
private noncomputable def shape : Shape := (BankGlue.unpackShape 415 0x6291457887088857388894570888738885708889214507348582988973485888907342982918848688973429829188486889570352982918868582983529829188586829897032916986974899629829188329691875899629829188954073298688973298588907329586986829897352982969858682989470329486986848298329486986829897032969741889962982974899329697548999629829758999145708887038828885702882888702318888231888894570888702388823888857028823888870236888823688889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2172928.mids PN4.CrossLeaf.Archive.CrossStrict2172928.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2172928.numeric) 131 125) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173184.mids PN4.CrossLeaf.Archive.CrossStrict2173184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173184.numeric) 0 10))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1571 73)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4658
namespace PN4.BankArchive.Chunk4659
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5168010; DFS class starts [2173194, 382572, 28263]; lengths [80, 46, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(1280,2560),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687107683155396641296967570978243784765440
private noncomputable def shape : Shape := (BankGlue.unpackShape 251 0x76154298293894293088929308895294830889429368892936908891429530788788930768488876888929530768298876858889307629829868876298298688929543078878893076829887685888943706829868298088937062982986298295880688682989629148589485892914588587389954878847887308899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173184.mids PN4.CrossLeaf.Archive.CrossStrict2173184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173184.numeric) 10 80)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1644 46)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4659
namespace PN4.BankArchive.Chunk4660
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5168261; DFS class starts [2173274, 382618, 28263]; lengths [223, 165, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(0,2560),(-2048,0),(-2048,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643270072990256687107683053984593278709218858507662555136
private noncomputable def shape : Shape := (BankGlue.unpackShape 775 0x3765021436958789836958718996958891438837688889920143697481899697883697105899996971893899910437684888837692189869288697889925014375486884688618918958482698876858488586883756189189610288991024888995682886298218918976581895189108995688682989901437461891896102889912058890899426988269189618918976481894189105889964884829837610524884884288238889910254838843881388954884871898996291058899210548848789991058899761058488991052984298298996129892915889995014732588858838873528826818985826888325888899041732486189189488482688823488889173261058899105889961891892618910588996818932618918982681898992695104735888973582985889991407348298486889907329691896298298999615048894089991504878894078890723888999761504298298940298929089950291438937889991290437688893768298899962915848992915089480899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173184.mids PN4.CrossLeaf.Archive.CrossStrict2173184.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173184.numeric) 90 166) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173440.mids PN4.CrossLeaf.Archive.CrossStrict2173440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173440.numeric) 0 57))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1690 165)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4660
namespace PN4.BankArchive.Chunk4661
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5169036; DFS class starts [2173497, 382783, 28263]; lengths [402, 54, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(2048,4096),(0,2560),(-4096,0),(-4096,0),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192643267079834902736520219118758558620627901206403477434368
private noncomputable def shape : Shape := (BankGlue.unpackShape 911 0x54073426888256886818868864884825888324858882688873254884868858488658858288325888288073256188188614884808814808840880886581885818862581888251881488488581883256886188188588268588873526189189688261089910488996189189658218985288210899189325189168895882685888407342618818868826158858815808858788618818864821888428821588588832486818848826888732461891896158891588941891688962481898248158894818932481688918926848880732614508807887885708880738887388845088708885078878870328883288808814570888702388823888088570238882388808870231886888231888808845078878870238882388808857023888238880887023688688823688688808288614588588458858814588588458858788621458858854884838814885882145788708885738887038888547887088847088870388388814858854884883261485894858914858845885886188188261881488588688732615048890487388899150487889407889072388889961508908991508948896215089488915889215048890487889915808993261584899150894889168892618915889688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173440.mids PN4.CrossLeaf.Archive.CrossStrict2173440.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173440.numeric) 57 199) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173696.mids PN4.CrossLeaf.Archive.CrossStrict2173696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173696.numeric) 0 203))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1855 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4661
namespace PN4.BankArchive.Chunk4662
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5169947; DFS class starts [2173899, 382837, 28263]; lengths [150, 115, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(0,2560),(-4096,0),(-4096,0),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439233634639937425811081335782003563943521378875579627466682368
private noncomputable def shape : Shape := (BankGlue.unpackShape 529 0x1629450388388038837898503789837898924503748188978937584829897890374298291889768481889374298291889768482989503729581889768582989375298296989758682989037291694896948997629829188937291695896958997629829589945078978907388973889507388973288890732688828897321888268889629405388378985789738895037898378989254073295886829897329858298907329586918862982989732958189568868298940732948698629829897329481896298298903729691489489976291882918589973291695899629189291899540738897388907328889732888940732888973288890732681888268889732168898268889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173696.mids PN4.CrossLeaf.Archive.CrossStrict2173696.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173696.numeric) 203 53) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173952.mids PN4.CrossLeaf.Archive.CrossStrict2173952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173952.numeric) 0 97))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 1909 115)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4662
namespace PN4.BankArchive.Chunk4663
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5170476; DFS class starts [2174049, 382952, 28263]; lengths [116, 81, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(0,4096),(2560,5120),(-4096,0),(-4096,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919606165934085018863639313587896140548982636353712844800
private noncomputable def shape : Shape := (BankGlue.unpackShape 393 0x761540298298290389389429038938929036978893697889540298298290389389429038938929036978893697889145290378893768889290376848188893768481888952903768581888937685888929037618812982986829893761882918868298952904376848889376858298688943768889376858298688929403768482986889376829868890376298291886829893761298929189682989614295808829508892950884088912954088087894088073899738992950488488408807389973899)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173952.mids PN4.CrossLeaf.Archive.CrossStrict2173952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173952.numeric) 97 116)
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00186.records PN4.Certificate.Domain.DomainBlock00186.all_ok 2024 24) (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 0 57))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4663
namespace PN4.BankArchive.Chunk4664
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5170870; DFS class starts [2174165, 383033, 28263]; lengths [506, 9, 0]. -/
def input : Box := [(8192,12288),(5120,10240),(4096,8192),(0,5120),(-4096,0),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179623378511485286148475677133852035133195155431424
private noncomputable def shape : Shape := (BankGlue.unpackShape 1029 0x573612450880880588583885408808804884882054884838854884838845088088058858812405788788587885087880788738880548788488548848820457887388857887388854788788473888738880547887884884588587886150488488248808805428828828845882588810524884884288288245885884588588054238882882488488254884878845885883162504888488504888088205488488485880548885886205488848805885882045888588058858816054888288054882882488860548882880258858825888736124058853887388805838853788837698878840588588058858788240538878853887388850388378880736988873692888845088088508808788124057887388857388873488880573888731886888573218886888732186888682883884508808788058857887882405738887318988573288887324888688850736888873268886888073268886828838873261881886886821888388450880878850878807887388861425808808852088820880882450880885088088408858088142058858788058858825087388807388873688885088088245087880788738885078873888073688887368888405885885088087883162458809589458809824085885088088458808862458850889458808824085885088088408808816248589488245885884808862480880882408858088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2173952.mids PN4.CrossLeaf.Archive.CrossStrict2173952.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2173952.numeric) 213 43) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2174208.mids PN4.CrossLeaf.Archive.CrossStrict2174208.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2174208.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2174464.mids PN4.CrossLeaf.Archive.CrossStrict2174464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2174464.numeric) 0 207)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 57 9)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4664
namespace PN4.BankArchive.Chunk4665
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5171899; DFS class starts [2174671, 383042, 28263]; lengths [594, 23, 0]. -/
def input : Box := [(12288,16384),(5120,10240),(4096,8192),(0,5120),(-4096,0),(-8192,0),(-4736,0),(0,4736)]
private def inputKey : Nat := 37316251726625731420919600179623378511485286148475677133852035133195423870976
private noncomputable def shape : Shape := (BankGlue.unpackShape 1233 0x573160524884882483884885248882483884880254878847887388854884885248788488247887388848860254884788388548848852488824838848802548788473888738885488488524884882478873888488160548824888528824888054288288248788488548288248848860548824888548828805248848824878848852882488488310625848848825848848862588588258488588602588825888025848882588816028858802588858288602882880258882887316245038878807388873888503788873698880736928883887369288698388405878858788507887880788738882450738887388807348868887328828838850732188868838873258886883880732168868882681888388732618818818826818883288840587885878850788788073888738886240573888736988857388873698885073698887369888073692188869838873692189869838804587885788788458858788240573288887324888688388573288887324818982688828850732688868838873258189868838807326188188188268188832888732168891892681896883288804578878857887388845878857887388861254088088408803883885048848840880882504884884088038838805848858488125407887880738887388840738887388807368888736828883885048848840880788788250473888738884788738884073888738880736828888736828888054884878854884878831264058858850889450880885088087896048848804884882640588588058958940588588508808860488488048848816250884890882508840880880588588620488588088205848858488088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2174464.mids PN4.CrossLeaf.Archive.CrossStrict2174464.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2174464.numeric) 207 49) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2174720.mids PN4.CrossLeaf.Archive.CrossStrict2174720.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2174720.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2174976.mids PN4.CrossLeaf.Archive.CrossStrict2174976.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2174976.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2175232.mids PN4.CrossLeaf.Archive.CrossStrict2175232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2175232.numeric) 0 33))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 66 23)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4665
namespace PN4.BankArchive.Chunk4666
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5173135; DFS class starts [2175265, 383065, 28263]; lengths [349, 60, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(0,5120),(-8192,-4096),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066301946756062404278376275424769016481523618045952
private noncomputable def shape : Shape := (BankGlue.unpackShape 817 0x0371640258858825885880258388588528823788878840258858825885882508808788058858864025885885288288502388828820378883788807887388804258858852882388845288288528823888164025888258880258882588588029488294886042588825878958842588825878958802958488294858871460298588052982985829860529829852982980529829852982984602958858805298298582986052982985298298052982985298298106458858845885829846588588658858298064588529829845885298298645885829845885829837614025885882588588502388823888203788873888078878840528828852882885028828802378878878827388878814025885882588825088078878805885884058288582880528827888528827888614025888288250880880588805482882487894882584885881402982982908802948829488716450880298850298802982984058858850298802982986450880298850298802982984058858850298802982981640885088088408805885886054884829858488054884829858488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2175232.mids PN4.CrossLeaf.Archive.CrossStrict2175232.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2175232.numeric) 33 223) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2175488.mids PN4.CrossLeaf.Archive.CrossStrict2175488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2175488.numeric) 0 126))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 89 60)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4666
namespace PN4.BankArchive.Chunk4667
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5173952; DFS class starts [2175614, 383125, 28263]; lengths [620, 114, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(0,5120),(-8192,-4096),(-4096,0),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038545141732911074320811180494079619829381670662207502316232704
private noncomputable def shape : Shape := (BankGlue.unpackShape 1467 0x037164250838808388508808820537888318788788537481888788734818288481883188805788788578874818882405885885018871881880182881288487884058885088088462503883880388388508808820588538848805885886250317889189374818848188748880371891897481891893471888712882881884788718818805738887189857481883887481828828825013889438876891880148288941881788768980578818957689872888126450880885087890789738899640885088088408809588264508808850738897388907388973298899640588805885884088058858871462958829088629058858788295088088462950880882908588629503893890788738982950878808788164295882958842908829509809864290882950880884290882905885887361425038878807388874888508808825073486884883488873486884858834888074388316886881883482884887463888362888618884388326898298507483888748688807486888748688488425038878804838848788058858825074388365888588348288488743883658885883486888047368883887361882881688688321888188476388838876321898298328829832689829850748688288768880748268882488874862888288142058858805885882507486894839874868948804788761889288468967288890578878858788420584885880588588250478876896894876898046788967218882889468967288288905788768985876898146529088290885290882908865290788788290738987389852907888290788748884650298298290885029829829088650297882978829073898738985029788297882907488874888316245088088507388973889073889734888945885088088294088508808826450880885073889738890734829889732988996405885880588588048588485881465298298529829856290882908829608808846508829850298829829650880885088088)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2175488.mids PN4.CrossLeaf.Archive.CrossStrict2175488.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2175488.numeric) 126 130) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2175744.mids PN4.CrossLeaf.Archive.CrossStrict2175744.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2175744.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176000.mids PN4.CrossLeaf.Archive.CrossStrict2176000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176000.numeric) 0 234)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 149 114)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4667
namespace PN4.BankArchive.Chunk4668
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5175420; DFS class starts [2176234, 383239, 28263]; lengths [743, 167, 0]. -/
def input : Box := [(8192,16384),(5120,10240),(0,4096),(0,5120),(-4096,0),(-8192,-4096),(0,4736),(0,4736)]
private def inputKey : Nat := 37316251728574038544749408066393292002192160618927952072796176210774707953664
private noncomputable def shape : Shape := (BankGlue.unpackShape 1819 0x0736154023888238878820788388087882403788788371888788017887388873158858688185883185881884078873888071888736881883885024788788478878824788758884788788240731898318987358688581883581885880715838893688189753883618818818853883628881884071898736881883880763888876388588238881520488478880488488204788718884738839876188961889408788078876898520488487880488488240788758689586890765889586897586388958689047887388847689876898164502982982908788502982982907887389854029829802982984290878829078873898650429788297884298297884290788738982907389873898502948842982982904788788473898738983162540880884087890789738895048848840880882905895488488625048848840738897388907388973588895048848804884882950488804884881650488482984290882908850298298290948829605848858488058488584887316540237888788237888788203788837887880738887388824037584818858488758887358486885883588803756881688688582188875818488581887351886188288581829835821888582984073688838873688880736288858288388736588858288328882540788788078873888407368948839873689488398076581838896398976358858893958840578876888587885078878807628898762889865024738887583883884788718882478873888478878824073586488858488358488588735864888584883582888075318883612882881881688688531888321886882987531898316288891089935821898581890473688588388753883628882188832888473688887358618985828832888520478878847887189804884882407586488958689765848895868907568961388288956896288975189613889951896288904768987628898478876189981564029829802982984029829802982986402978829788290738987389842907887882907389873898560429829842982980429829842982986042973898297358898294788738980294738987358898294788738983162540880789789407388973889073298897358889504884884088078978929405885885088088625048789488407388973889073582985889735829889504884880487894878929508804884881560482984829829088296048848804884885062982982968829604884880488488)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176000.mids PN4.CrossLeaf.Archive.CrossStrict2176000.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176000.numeric) 234 22) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176256.mids PN4.CrossLeaf.Archive.CrossStrict2176256.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176256.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176512.mids PN4.CrossLeaf.Archive.CrossStrict2176512.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176512.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176768.mids PN4.CrossLeaf.Archive.CrossStrict2176768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176768.numeric) 0 209))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 263 167)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4668
namespace PN4.BankArchive.Chunk4669
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5177243; DFS class starts [2176977, 383406, 28263]; lengths [615, 108, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(0,2560),(-4096,0),(-4096,0),(0,4736),(0,2368)]
private def inputKey : Nat := 33132357879178824452688484429406435011817476272412191178136099805549031350272
private noncomputable def shape : Shape := (BankGlue.unpackShape 1445 0x62045317887084888178878817308883887308486884808832488848851730888388730865888085883085880881703883628886883082880887036288868836248588488248882968830288264889688082984573148688468856886288814858848582983148288482588818488713468862088828842982968834268868862085880882085888429829086881348268984829834288260889688482985713650880828858082885088086488835608288288602882488488208488088548088048298429829831658288298256896084889658881582985298294881736024858848824588581878848588204884588588084880648298298642982958829488326048848588960848808829084887360245818851881808788458858188245187488817887480838848388517887580838858388170838808870368883628828829832086898082984578871888571888718208688818820458858188451881868951868916896708889048588458858618890294688658882946588588657887188858788326045885884587895718897182399899640880858848088294086880868840571838887148848288188571388368848818388714826888423888236888688128823888057168836888183887160888203883688688638881288238885716328882882365848885868863888213883886887163208488820888230880883882630488458858840880858834808848088634884883882136888364888688183882405178876898176898764889288571638896482889128826898176482889248689876428823993889248639996890517388873689689689176083889608896703883298298208399895716329858896329858298916288962593998916720399399308808823993989672399304894890489489239939589945071888761889801873888761828892188850718388188761823888968907138862889218887612388823489489892618898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2176768.mids PN4.CrossLeaf.Archive.CrossStrict2176768.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2176768.numeric) 209 47) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177024.mids PN4.CrossLeaf.Archive.CrossStrict2177024.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177024.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177280.mids PN4.CrossLeaf.Archive.CrossStrict2177280.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177280.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177536.mids PN4.CrossLeaf.Archive.CrossStrict2177536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177536.numeric) 0 56))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 430 108)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4669
namespace PN4.BankArchive.Chunk4670
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5178691; DFS class starts [2177592, 383514, 28263]; lengths [147, 48, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,2048),(0,2560),(-4096,-2048),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452405021329576934057266070514580786508468104224768
private noncomputable def shape : Shape := (BankGlue.unpackShape 389 0x05371480968891482889714809891488973142880962882889148092989314820988914829895734158688586881568862882885688620988288418588158298582968831428825868982485868968814858298485829874312608886882609588098609881296882968831260588548788487188805885848860588588085882609548788487328883880958486788960958788095881290688658882960958809588341268982609898216085889609587899160888609884129829812968829688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177536.mids PN4.CrossLeaf.Archive.CrossStrict2177536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177536.numeric) 56 147)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 538 48)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4670
namespace PN4.BankArchive.Chunk4671
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 5179081; DFS class starts [2177739, 383562, 28263]; lengths [40, 20, 0]. -/
def input : Box := [(8192,10240),(7680,10240),(0,2048),(0,2560),(-2048,0),(-4096,0),(0,2368),(0,2368)]
private def inputKey : Nat := 33132357878204685754754330452450693952641812227541908838594366373093514960896
private noncomputable def shape : Shape := (BankGlue.unpackShape 119 0x57130965828858809582989310958288910958298971309624588581894588588245885884880929468858688931092645885889648889109294889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict2177536.mids PN4.CrossLeaf.Archive.CrossStrict2177536.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict2177536.numeric) 203 40)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00187.records PN4.Certificate.Domain.DomainBlock00187.all_ok 586 20)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk4671
