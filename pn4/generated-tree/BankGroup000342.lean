import CrossFrames4874240
import CrossFrames4876288
import CrossFrames4878336
import CrossFrames4880384
import CrossFrames4882432
import DomainBlock00493
import DomainBlock00494
import PN4.KeyScan
import PN4.KeyStrict
import PN4.KeyRaw
import PN4.BankGlueCaps
import PN4.BankGlueDomain
import PN4.BankShapePacked
import PN4.Checker
import PN4.CrossLeafBankShape
import PN4.CrossLeafModelBankSound
import PN4.LocalCapData060
namespace PN4.BankArchive.Chunk10944
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11893749; DFS class starts [4875079, 1010038, 61858]; lengths [93, 74, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(-5120,-2560),(0,4096),(0,4096),(-4736,0),(0,2368)]
private def inputKey : Nat := 33132357877230517328858682529038573274592126139235825466907877100755980673024
private noncomputable def shape : Shape := (BankGlue.unpackShape 333 0x605429170839808398703983929808298291788740888488294178870888178876988452971039698396929839290498498139290882939598297153969869853929839815398829588295174396988439887439298398429887169839698139839802954710839803983929810882987180881884718398188718882945739129688296088088296183983987391529882982968857143988439298398291887139839298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875008.mids PN4.CrossLeaf.Archive.CrossStrict4875008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875008.numeric) 71 93)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 374 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10944
namespace PN4.BankArchive.Chunk10945
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11894082; DFS class starts [4875172, 1010112, 61858]; lengths [772, 156, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(-2560,0),(0,4096),(0,4096),(-4736,0),(0,2368)]
private def inputKey : Nat := 33132357877230517328858682529038573274605418622017770662153619410831296978944
private noncomputable def shape : Shape := (BankGlue.unpackShape 1855 0x6402510697886973883896907388389734984983298916908788690857888517308869838873086986908832882887186938818288521697304984959804984959830598598969730495984959298049598495929830295982959897136902882498869208498832690498498690849869249088498312690888269598698216986959818821697538088853898695730849840988329897388389713698698369528886928831826988692882051690838869340888478986918388516943788708893886943708588298708298937887896913788789374888748890513883788698178876988573146988469288869184883182488869288736918869188318882045107388388736886488288329828807368868288329828873654888298624884882458884882396948835886881708388083887038835886858803883588288517086880828870688463883886880288423988817688688760880838863882884517036548882986458828824588848836542988488452988298645288288258882451888588458858802396958835886882396954888354888658848870364529829829829548886425188858825885882451808788188518884518885883452961878818739882968188296588518886452169869078873883891788769288288218695881878825186948818851878882451087388807386882887348864882882396988108857088878851488470888788187884517887208888187885718887882039694588588396945718208889789578980354888648848834569868868865498488458858817503868863828838288638838088502398863882398863883887530682986488298602882488488028824884883086886088082885239690848830886882639939868851740638838863828838288638838288420688688380882688874630829802882588830298298208588085886308828832982884203969863993983088688263993983881763848843858886388248887645388838843588528883884638825888386880457108238880238882358868838812882083888710882083888188571088248881887182881884571203688688345888648848830848808688203458886488488345688688685886457888588458858830488648848804884588821308488086883068865888058845888138836885887126388088388253088608808868838588213883858818857142386888288243088688388438882148843888188713288288234886883882183888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875008.mids PN4.CrossLeaf.Archive.CrossStrict4875008.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875008.numeric) 164 92) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875264.mids PN4.CrossLeaf.Archive.CrossStrict4875264.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875264.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875520.mids PN4.CrossLeaf.Archive.CrossStrict4875520.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875520.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875776.mids PN4.CrossLeaf.Archive.CrossStrict4875776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875776.numeric) 0 168))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 448 156)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10945
namespace PN4.BankArchive.Chunk10946
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11895937; DFS class starts [4875944, 1010268, 61858]; lengths [77, 67, 0]. -/
def input : Box := [(8192,12288),(5120,7680),(0,4096),(-5120,0),(0,4096),(0,4096),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439234026964782289530382570335459753132894544513909368777891840
private noncomputable def shape : Shape := (BankGlue.unpackShape 287 0x32965490972989094729897198905472989789478985472968897298947298978926905417082889720839908388912887208889417897239989178972889547120399399308808598203993993068868805985989712439984882439939943888947125688838825399688538889712399823998969540721888972138838838890789721888904884721888972889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875776.mids PN4.CrossLeaf.Archive.CrossStrict4875776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875776.numeric) 168 77)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 604 67)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10946
namespace PN4.BankArchive.Chunk10947
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11896226; DFS class starts [4876021, 1010335, 61858]; lengths [75, 101, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(-5120,-2560),(0,4096),(0,4096),(-4736,0),(0,2368)]
private def inputKey : Nat := 33132357877230517328858682529038573274592126139235825466908597687691476230144
private noncomputable def shape : Shape := (BankGlue.unpackShape 351 0x605429710929394989129093989291740939882989294751098918915889176982989542971293905985969829395909698291395983959829741392969829396981396983969829148839842975291396983982918829539882971396948839695883929829054739109298939291897139298912989473915889392987391892985473929610858854888158854888296391883918873929148868829618884739295688829658887392968829688)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4875776.mids PN4.CrossLeaf.Archive.CrossStrict4875776.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4875776.numeric) 245 11) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876032.mids PN4.CrossLeaf.Archive.CrossStrict4876032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876032.numeric) 0 64))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 671 101)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10947
namespace PN4.BankArchive.Chunk10948
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11896578; DFS class starts [4876096, 1010436, 61858]; lengths [154, 181, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(-2560,0),(0,4096),(0,4096),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378630924528552082831518531467123067991029699260718664415993856
private noncomputable def shape : Shape := (BankGlue.unpackShape 669 0x425069109734959949299329498993691704959949592918929590849870949592992996971490592985929949095929990691509378978978896953170488429982909870949829098714082980884909299917384883897384883895073109269498698969120949889312096988969218987321690498495986949099169590886959498692149099490991498495983216959088695949916986982691598598691880769138892691893887356921098098188692886925148848985188832569188858826958882506913409788847898969431702985298829088709529829829099170298298970929588931708887098298172989729890691348848896931457888845788858814758898457898789053176988969718986973189189189537469120888209886918824169891884188876942180991892886924988376914882882698876918288698)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876032.mids PN4.CrossLeaf.Archive.CrossStrict4876032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876032.numeric) 64 154)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 772 181)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10948
namespace PN4.BankArchive.Chunk10949
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11897249; DFS class starts [4876250, 1010617, 61858]; lengths [68, 24, 0]. -/
def input : Box := [(8192,10240),(7680,10240),(0,2048),(-2560,0),(0,4096),(0,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035591924698622037754772777769368112453461728050586607616
private noncomputable def shape : Shape := (BankGlue.unpackShape 183 0x541709329546888688624588588458882451898588458858809239694588836588588648848891709436829862882886838824093969809840988941730956888095628828868830952988092569888917638488380986388382889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876032.mids PN4.CrossLeaf.Archive.CrossStrict4876032.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876032.numeric) 218 38) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876288.mids PN4.CrossLeaf.Archive.CrossStrict4876288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876288.numeric) 0 30))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 953 24)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10949
namespace PN4.BankArchive.Chunk10950
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11897435; DFS class starts [4876318, 1010641, 61858]; lengths [656, 284, 19]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,0),(0,2048),(0,2048),(-2368,0),(0,1184)]
private def inputKey : Nat := 31040410952532925146612808254542500814978572708199530539511897533716510042112
private noncomputable def shape : Shape := (BankGlue.unpackShape 1917 0x10329546180978873918829868788648847888642510869788096973882881869851788709698818788251869488698518788824510788738688288097329862882882396988108588095738888510848809478881809488457180928821888718885718888329456710829829083982987392918688293986718529882987392982985674188848873942988298671888739886425169073883897349849832989697034984983495994959803298932949896915708888570839808399788571692083888692038834984983882169869388183887168865992588821869882569417088870838838918788691488457888857416886828818824188887681882882451703298628824888329458886425885882882458858845888023969838823969488453888388703294588862458884882458858845888329456188183986885688864251088a18851878882518698858824a5a18845a1885788802396948834884588823969457a98588453698698388358868815703883298688082398870880885703868832986288248882039839698083887083868820888514703883298688082398870888470329868823968588386882083969808388708268882881475088887884750868885288875888457210388453888388034884883456888588456888688108808458882108808458881887215885083888188218885724180888488248887182888309296547293909189293987429882984752988298754888854397296091890982968873929488298439752988298397298864092569709349159994915929893092999695709318914889309298971893895769230914989094919930918909189269310999199369869876952380983882882695388882095694730918909129893092989738098389694573883897885788809574638823098098388682882469388848876389428882698820945709312945607887298839a6087883978856478883978868398964125a69a57a2a87085a88912569a6948857468888788921a9145a7a857a878892091396945a7a957a97899091345697896885688845697896886588588957093291488961428828892148891488920939691488909318916889730918909618928823909698388547091239658854888358865885889209139698910938688971092688688921098918945709168388921098918973868828857189288788094572091345682886885688845678878868865885889109368848892109543888388910989725093189168893885189825189885724109386889189418982418988724518988824888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876288.mids PN4.CrossLeaf.Archive.CrossStrict4876288.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876288.numeric) 30 226) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876544.mids PN4.CrossLeaf.Archive.CrossStrict4876544.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876544.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876800.mids PN4.CrossLeaf.Archive.CrossStrict4876800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876800.numeric) 0 174)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 977 284)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block60 PN4.Local.CapBoxData.ok60 418 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10950
namespace PN4.BankArchive.Chunk10951
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11899352; DFS class starts [4876974, 1010925, 61877]; lengths [89, 74, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,0),(0,2048),(0,2048),(-2368,0),(1184,2368)]
private def inputKey : Nat := 33132389797807386099196949381167979368961031228479259673965696902721506928640
private noncomputable def shape : Shape := (BankGlue.unpackShape 325 0x1239690457180928897188957898457120849808820399493990849897128825088889571488420888897182889306549885488488654984884572989858864590878805885789804588588457218889858823969094572091493999109598997250913999399518989574210939991892189897245189888936549098094885409729890972988094788865490972899409728880985409721898909788409788098)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4876800.mids PN4.CrossLeaf.Archive.CrossStrict4876800.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4876800.numeric) 174 82) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877056.mids PN4.CrossLeaf.Archive.CrossStrict4877056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877056.numeric) 0 7))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1261 74)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10951
namespace PN4.BankArchive.Chunk10952
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11899677; DFS class starts [4877063, 1010999, 61877]; lengths [97, 25, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,0),(0,2048),(2048,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035594917808303365277358542722040364378702139036320950272
private noncomputable def shape : Shape := (BankGlue.unpackShape 243 0x751306298298296488488602488488425698858828802488488245187888518884788830929648848862409569880958809457888820945738828885488809458883160880882968816084882088088624888209885213969048848839690948813086886088088360980986488098239169869813868838688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877056.mids PN4.CrossLeaf.Archive.CrossStrict4877056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877056.numeric) 7 97)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1335 25)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10952
namespace PN4.BankArchive.Chunk10953
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11899920; DFS class starts [4877160, 1011024, 61877]; lengths [142, 49, 0]. -/
def input : Box := [(10240,12288),(7680,10240),(0,2048),(-2560,0),(2048,4096),(0,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035591924698622734653060231851341285444657748312017889280
private noncomputable def shape : Shape := (BankGlue.unpackShape 381 0x574163029829588205885469888085883290858820588541878884188805885886309295882095469788848809547888832909547888820954718928884578888095478888163298208883298208886329820988329820980984123969085883086886088088239690957898360980986095880981263993983868826399390983868874516308828832982886309828832982098816838838688163885388856388388688145263993983886883588688452639939838688239885268888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877056.mids PN4.CrossLeaf.Archive.CrossStrict4877056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877056.numeric) 104 142)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1360 49)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10953
namespace PN4.BankArchive.Chunk10954
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11900301; DFS class starts [4877302, 1011073, 61877]; lengths [288, 47, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(2048,4096),(-2560,0),(0,4096),(0,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035591924698622037754772777771844030310964351557680783360
private noncomputable def shape : Shape := (BankGlue.unpackShape 669 0x450712093548886488488093688688921093688488913889721306458885488488645728888588457238888788588645078872183888808788058857888045885884572188887885788836540972388880978809488540972386888809788094788864509723698698880972888095724888878845097210989880978809578881360858805885884508688688658808836548809854098809865409884885488488213654988085885408698688648883654988548809865498488548848813688588368858807123809838892138891897251308688608488088360980986488098318816886885138688368868818825138688368868818851888057124093888488912488897123888912889572413086886088088360980986095880981386883868841386883688688183882143888436886888148838872143868838845386888388138838821388388388)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877056.mids PN4.CrossLeaf.Archive.CrossStrict4877056.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877056.numeric) 246 10) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877312.mids PN4.CrossLeaf.Archive.CrossStrict4877312.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877312.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877568.mids PN4.CrossLeaf.Archive.CrossStrict4877568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877568.numeric) 0 22)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1409 47)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10954
namespace PN4.BankArchive.Chunk10955
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11900970; DFS class starts [4877590, 1011120, 61877]; lengths [81, 109, 0]. -/
def input : Box := [(8192,12288),(7680,10240),(0,4096),(-5120,0),(0,4096),(0,4096),(-4736,0),(2368,4736)]
private def inputKey : Nat := 37316315567779439234026964782289530382570335459753132894545234496304273448960
private noncomputable def shape : Shape := (BankGlue.unpackShape 379 0x2396954071209399093889972139939913659808598596983659859869598907124098889972143993994399399143888436886988940712399388997251399399139939951388388188901723998997214539988543998813883889365490719997293989047298971999472989729895407298972968890729897298904729897894729897298965490973298298940972389890973889540721898972136888368859838890721898972183888940721898972188890728897218889)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877568.mids PN4.CrossLeaf.Archive.CrossStrict4877568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877568.numeric) 22 81)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1456 109)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10955
namespace PN4.BankArchive.Chunk10956
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11901352; DFS class starts [4877671, 1011229, 61877]; lengths [104, 111, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(-5120,-2560),(0,4096),(0,4096),(-4736,0),(0,2368)]
private def inputKey : Nat := 33132357877230517328858682529038573274592126139235825466907877100756249112576
private noncomputable def shape : Shape := (BankGlue.unpackShape 429 0x645290712939496982939496981293949829395987139294982959039498929139498395982907513969839296981698396985139298298139829875129829398129829852939829852907412939829398139839841298298182987412982939818298412982981829829071396983945888391829875418298188398542988398294507391296488488296458885882963918839873929614885488815885883929618818807392956888296887392956888293958850739412982981882968873942968829864298839298073929188298739298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877568.mids PN4.CrossLeaf.Archive.CrossStrict4877568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877568.numeric) 103 104)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1565 111)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10956
namespace PN4.BankArchive.Chunk10957
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11901782; DFS class starts [4877775, 1011340, 61877]; lengths [217, 176, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,4096),(-2560,0),(0,4096),(0,4096),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378630924528552082831518531467123067991029698540131729188876288
private noncomputable def shape : Shape := (BankGlue.unpackShape 785 0x54201697359490885949298359294989697359492908859492908832959498969173594908859492983592999735904999594929089329594989073169259498498269495986949598691259498598259498598321695986959498169869826915985986918873169249598498269495986949869215949859498149849832691498598691882691598598694982069143758829875298897388389437529829829875298298937298872989697413588529883508908952982981388382984312982989318890734169288269869818698694218882883241869884882694888734216986981882698869421888832469884882694888240695173488488329897342982984298298329891738838973883896957134884883048892948831298298973188188318890693175888754888588715885488896975341888418883885348893894073695128824888188695182881883526918886986925888735692188869288695218888352698869869258880736918869288369869873692588869288326988698)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877568.mids PN4.CrossLeaf.Archive.CrossStrict4877568.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877568.numeric) 207 49) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877824.mids PN4.CrossLeaf.Archive.CrossStrict4877824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877824.numeric) 0 168))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1676 176)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10957
namespace PN4.BankArchive.Chunk10958
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11902570; DFS class starts [4877992, 1011516, 61877]; lengths [755, 211, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(0,2048),(0,2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192839432495422116337718313642100263385927158689111744737280
private noncomputable def shape : Shape := (BankGlue.unpackShape 1931 0x01734529608808188629088290886529088298295088865420186981869801881878820818808842081880882088088245018738881788738688288018588185885018488184880884501878818788088508808823969540188188088408808834569088688658858865498488450880885887345296017887298298178872982980139788397298298391788729829829601878818788018397883971888295601848818488018739883978860880788788654201697088389697359859498329891697598389697359859498329890176982887692388826988716986923888218698188201694886947388881694886947388880718468881887418698828824016958869573888869158857888018694886918588407186881887186858868807188876888245017308488608808288239698088730452988298452982982986045888542888288204884588804884882396904884880548884588588173458886588248882396983887345296882982958865428828824888245180888588458858823969458884358868838688015738888573088628828826888768881573888788573298628828826888768885014738888473298628828823969887388814738888473298268882398873888017884756888878817887453888848845071208882038688348868848821848887123888234588846886884882184888071825888218887182588828850718428882887184288828807188872888239694507128820598598498971239982493994989071852888971852888950718488971848890718897893456907298972989608808865088850880886549088408808845072889728890885088088713452906818868860298298290882950688808865420186988018882088088240880884088088245017887388388189018588850184888088450187888088508808834052961788739298839718298298296187883978892905641888397886878896254016975983896970598920399938990169869478889046918578886951888945071698692388821869889076858858895074188828890788924501730488865882882396983887304529882989605488288902458884889239069488903848899015738888573089680892398873888905147388884730892688823988738887184588841888945071238882308904889488218488890721858882889057428888788912396945078980885088088345690886885688688465985088865885882396945071288204989899075188899507418889907899435690789906889659089507899089356089089068896508908950898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4877824.mids PN4.CrossLeaf.Archive.CrossStrict4877824.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4877824.numeric) 168 88) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878080.mids PN4.CrossLeaf.Archive.CrossStrict4878080.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878080.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878336.mids PN4.CrossLeaf.Archive.CrossStrict4878336.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878336.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878592.mids PN4.CrossLeaf.Archive.CrossStrict4878592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878592.numeric) 0 155))))
private noncomputable def domainPart : Key.Checked := (Key.append (Key.domain PN4.Certificate.Domain.DomainBlock00493.records PN4.Certificate.Domain.DomainBlock00493.all_ok 1852 196) (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 0 15))
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10958
namespace PN4.BankArchive.Chunk10959
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11904501; DFS class starts [4878747, 1011727, 61877]; lengths [143, 40, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(0,2048),(2048,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035594917808303365277358542722040364377981552101093830656
private noncomputable def shape : Shape := (BankGlue.unpackShape 365 0x07156342982982488488329488240888488638488329828856342908829824088088408808832940888240518885188808840880886348842888329824884881563298298239488384886388239885263993940880883468886488488638298239887513604888290886248848820488848830294688896204889408982045188889408908961382883089288312982981288208908951239694883488688263993940898304889648848863182981829823918838188)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878592.mids PN4.CrossLeaf.Archive.CrossStrict4878592.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878592.numeric) 155 101) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878848.mids PN4.CrossLeaf.Archive.CrossStrict4878848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878848.numeric) 0 42))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 15 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10959
namespace PN4.BankArchive.Chunk10960
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11904866; DFS class starts [4878890, 1011767, 61877]; lengths [214, 40, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(0,2048),(-2560,0),(2048,4096),(0,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035591924698622734653060231851341285443937161376790769664
private noncomputable def shape : Shape := (BankGlue.unpackShape 507 0x507413296858862508885882508885883296588508886250488488088508808825041888418880885088088132986288288329688625888258884123969588368868823969508883688658858812396983882396983887413290688826588058886588088329068588926508908905418888965089805889132982688688329688265880896884123969588368868823969508983680896588588213969839698138838807165438883884538288858845638288329828863883885638838868814526888688268884526883886882588874513298682883298628828863818831882885138688239886388388452139839698183882688388521888288)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4878848.mids PN4.CrossLeaf.Archive.CrossStrict4878848.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4878848.numeric) 42 214)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 55 40)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10960
namespace PN4.BankArchive.Chunk10961
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11905373; DFS class starts [4879104, 1011807, 61877]; lengths [366, 21, 0]. -/
def input : Box := [(12288,16384),(5120,7680),(2048,4096),(-2560,0),(0,4096),(0,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035591924698622037754772777771844030310243764622453665792
private noncomputable def shape : Shape := (BankGlue.unpackShape 773 0x45072134658850888658858864508808858845088088588436507887880885072888728880886507218888721888808788507288872888088365088850880886508808850880881346886884658858868836458884588845608886886588588213468868846598588688364598845888456986886588831688688148848872134568088088658858846508885088865885883456089078890688956089089068894560728889078896089089650890895089814356888568883688688453688688368868836858856888213468868845698868834659858868845698688568883148868841881880721536886848868853468886488488386885138688386881882513883868818838588725130886883048896488488168838688513883848818825318818688386885388850742136886883688658858813883882183881882413883881884388874213688688368089658858813883882183881882413883881884388807241388538881884388823188488388724518388388588458882458888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879104.mids PN4.CrossLeaf.Archive.CrossStrict4879104.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879104.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879360.mids PN4.CrossLeaf.Archive.CrossStrict4879360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879360.numeric) 0 110))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 95 21)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10961
namespace PN4.BankArchive.Chunk10962
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11906147; DFS class starts [4879470, 1011828, 61877]; lengths [99, 130, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,4096),(-5120,-2560),(0,4096),(0,4096),(-4736,0),(0,2368)]
private def inputKey : Nat := 33132357877230517328858682529038573274592126139235825466908597687691744669696
private noncomputable def shape : Shape := (BankGlue.unpackShape 457 0x6542907293915949699596949829395918872959103949899291395999290742939169869813929839298294391883987429390189929398429391892982940752939169869829391885293982987529103989929189529189298075439298391883946988529398398754293982983929852982982954073929615488488540888488154888548882963918839188739296150890899150898962939189392918907394296188188296886293982939873946291892918962982986293983929804739295618886882965888739296882968847392956189882965888739295688829688)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879360.mids PN4.CrossLeaf.Archive.CrossStrict4879360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879360.numeric) 110 99)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 116 130)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10962
namespace PN4.BankArchive.Chunk10963
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11906605; DFS class starts [4879569, 1011958, 61877]; lengths [216, 255, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,4096),(-2560,0),(0,4096),(0,4096),(-4736,-2368),(0,2368)]
private def inputKey : Nat := 33132357876256378630924528552082831518531467123067991029699260718664684433408
private noncomputable def shape : Shape := (BankGlue.unpackShape 941 0x52403697159492907488875888594929095982915949088594996971594929096985929490969399936970591492978899295901498996975901294989990694371529088298529099298129588295987152909929829993712985881298298712982989697430152988990152992989931089929189342915889298940732691594908859490996915949859498692159490885949088591498498326915949859498695982691598594986918873269590149899695910899692591498915949893269159099969159992691598969189073426915885886918826918869869241588598841888324691886984698826941888698734269018996958826986986924158898418983246918969846988269418986982406957314290882984290982981429088298294099098312949829997314882981488298312982989569730142988991029899329108999697310899108993189906953471881887887418298893748848874889695734189842988342988973488488389407352691498488691886928869521488498188288325691888588269588698735269108996918969288695210899189288352691898288692588807369542888869254888832695888692887352469888288692588832588826988)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879360.mids PN4.CrossLeaf.Archive.CrossStrict4879360.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879360.numeric) 209 47) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879616.mids PN4.CrossLeaf.Archive.CrossStrict4879616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879616.numeric) 0 169))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 246 255)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10963
namespace PN4.BankArchive.Chunk10964
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11907553; DFS class starts [4879785, 1012213, 61877]; lengths [67, 54, 0]. -/
def input : Box := [(12288,14336),(7680,8960),(0,2048),(-2560,-1280),(0,2048),(0,2048),(-2368,0),(0,1184)]
private def inputKey : Nat := 31040410952532925146612808254542500814971926568220605960147018210445052899328
private noncomputable def shape : Shape := (BankGlue.unpackShape 241 0x4529607129396982939498291887129394982939498291880739291688648882939688397296185881858829688296075129829818829875291882985298807392958829839729588298295607412982981884298847298298729880739429882983974298829860745888874588880739298298739298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879616.mids PN4.CrossLeaf.Archive.CrossStrict4879616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879616.numeric) 169 67)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 501 54)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10964
namespace PN4.BankArchive.Chunk10965
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11907795; DFS class starts [4879852, 1012267, 61877]; lengths [208, 109, 0]. -/
def input : Box := [(12288,14336),(7680,8960),(0,2048),(-1280,0),(0,2048),(0,2048),(-2368,-1184),(0,1184)]
private def inputKey : Nat := 31040410952045855797645731266064629936941597060136688741542349725931522781184
private noncomputable def shape : Shape := (BankGlue.unpackShape 633 0x542069173495908849592983295989734959290884959290883294959896971359492985949298359492908859492908813294989329594989076921349859834959849598138834984982691388359859831886987692134985983495985949831849818498269318498185983698698206941735885883298973529829852982983298917887388389694713588588352988529829812399832989718388182880746318992183881886828824691888488742638918388681882688824693888488240695173488488389734298842982983298917887388389695713488488342988429829813893298971838818389069451788738881885188869547183881887884788840765318888521838818821888263895188838875632888218388388682882638953888588076388425888826888765884588826888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879616.mids PN4.CrossLeaf.Archive.CrossStrict4879616.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879616.numeric) 236 20) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879872.mids PN4.CrossLeaf.Archive.CrossStrict4879872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879872.numeric) 0 188))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 555 109)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10965
namespace PN4.BankArchive.Chunk10966
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11908429; DFS class starts [4880060, 1012376, 61877]; lengths [671, 168, 95]. -/
def input : Box := [(12288,14336),(7680,8960),(0,1024),(-1280,0),(0,2048),(0,2048),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578701262952372525196553249887487377282919450230624675196928
private noncomputable def shape : Shape := (BankGlue.unpackShape 1867 0x450173452906818861881839a290688688295068868808688645201869818a018818769882081869808188250818698088508188088245a018aa5018aa081848845018aa0818788508188088245396901887a93969087893969508789088453086986908803883868853088688083887239645a0169aaa50169aaa06918a69aa435061788729829839a617298298729398298a0618788397188861588752988839a65017a8aa071868818871688a2a85a0aa3506184883971888641872988839a068398641888397886507184a828874a1882a8071888768488850aa0718887a82453969a396907a9a5396907a9a396907897a94536907298972989690789a30688687886087880878853608808788608788088308688608808871345296018818801839a39188296088018882956088088680886542018a18a0187a818788201869818698018882401869818698088401888088245a0a18a50a18a018488188450a18a01881885018818808834295601729887a298712982982980a39a60571829887885718888039a3929829560471888847888039a39298604788880397883982654a0aa40aa069a695a8a4650aa075a6882a875a825888a65074a2882a874a82488807684888758885a07a8728881239694507a97a907898507898088453697088969789368868835688865885882453969a39690aa396950aa07a97488945369702982989697a936088078886708887088853608870888670888708883680886788788051732940888624884882408884882643998394884688873294068868808864208569880882088088240518885a808588408588088264399399394088088430886886838817648838288268887329864882488826839838857132946888624884882408884882643905698883908839405a85a8058883406886880886408808840880881264399839488468882463993908863993984368868838688716288382886248848832982488821688683981848850471239650888508883088658858823965084698808850418884a80848835086880886508808850880881239695883868823969508883568886588588712396883882396858838688123988239698847132958826588508886588588329560880886882650469888088504a84a80488865088850880881239695883868823969508885368868838871329826888329826858868821398396981880457168388628832982881288268887186881887518688818588457123988239688386882183981887182882887518288852888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4879872.mids PN4.CrossLeaf.Archive.CrossStrict4879872.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4879872.numeric) 188 68) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880128.mids PN4.CrossLeaf.Archive.CrossStrict4880128.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880128.numeric) 0 256) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880384.mids PN4.CrossLeaf.Archive.CrossStrict4880384.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880384.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880640.mids PN4.CrossLeaf.Archive.CrossStrict4880640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880640.numeric) 0 91))))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 664 168)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block60 PN4.Local.CapBoxData.ok60 437 95)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10966
namespace PN4.BankArchive.Chunk10967
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11910296; DFS class starts [4880731, 1012544, 61972]; lengths [289, 6, 2]. -/
def input : Box := [(12288,14336),(7680,8960),(1024,2048),(-1280,0),(0,2048),(0,2048),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578701262952372525196553249887488615241848201542378155175936
private noncomputable def shape : Shape := (BankGlue.unpackShape 593 0x4507214530868860880883088688350888658858845360878802788827388886072888721888807887a83068868288608788088356088088086886508788088508808814538885884536886883885388821450888588457369869897388853887881874888721435680886885608808868835688856886884536078828802738888278886072188887288807a872888360880288860788808835608808868088560788808860880881435885883884536886883885388821453888588457369869897388857388881874888072514388843688688386881838851838882518488887251438884368868838688184885184888251848888507421386883588658881882188824188887421386883588568881882188824188880724518888488248887245188888288)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880640.mids PN4.CrossLeaf.Archive.CrossStrict4880640.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880640.numeric) 91 165) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880896.mids PN4.CrossLeaf.Archive.CrossStrict4880896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880896.numeric) 0 124))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 832 6)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block60 PN4.Local.CapBoxData.ok60 532 2)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10967
namespace PN4.BankArchive.Chunk10968
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11910890; DFS class starts [4881020, 1012550, 61974]; lengths [65, 66, 0]. -/
def input : Box := [(12288,14336),(8960,10240),(0,2048),(-2560,-1280),(0,2048),(0,2048),(-2368,0),(0,1184)]
private def inputKey : Nat := 31040410952532925146612808254542500814971926568220605960147378503912800677888
private noncomputable def shape : Shape := (BankGlue.unpackShape 261 0x295460729395969498293959872939591498929395980397296541888188548882968839729654189818954881892965888607429398298298742939829829807392946888293983974296882982984607529398298298752939829852988039729568882987392956888293986075429888298754298885880739298298739298298)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880896.mids PN4.CrossLeaf.Archive.CrossStrict4880896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880896.numeric) 124 65)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 838 66)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10968
namespace PN4.BankArchive.Chunk10969
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11911153; DFS class starts [4881085, 1012616, 61974]; lengths [67, 105, 0]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(-1280,0),(0,2048),(0,2048),(-2368,-1184),(0,1184)]
private def inputKey : Nat := 31040410952045855797645731266064629936941597060135450801503424639124371435520
private noncomputable def shape : Shape := (BankGlue.unpackShape 343 0x5406973495912908698299495912992909932959491899697359492910588995929491069899329594918990694731529829852982981529089298295089832918997318818832989694735291892918952919929189329588973588298239938940695734129829812982991429098298294699932918897318818838956973412989291892941089918932918996973189298329890694573818838978857888695473829838978847888)
private noncomputable def strictPart : Key.Checked := (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4880896.mids PN4.CrossLeaf.Archive.CrossStrict4880896.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4880896.numeric) 189 67)
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 904 105)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10969
namespace PN4.BankArchive.Chunk10970
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11911496; DFS class starts [4881152, 1012721, 61974]; lengths [487, 262, 128]. -/
def input : Box := [(12288,14336),(8960,10240),(0,1024),(-1280,0),(0,2048),(0,2048),(-1184,0),(0,1184)]
private def inputKey : Nat := 31040410952532932578701262952372525196553249887487377282919810524092422975488
private noncomputable def shape : Shape := (BankGlue.unpackShape 1753 0x5407239645a1aa51aa1069aa069aaa35416072939a291887a2939aa6072939a29398aa16047298298788472939829872988039aa60472982987887429398298298039aa41607529882987529398298298039aa6057298298788572939829872988039aa16074588884752988880397298839a6057888574888803929839a6451aa107a2a8a07aaa5107a2a8a07aaa107468a82688874a688268880768a28876489a2a84a15a0aaa2453969a39691aa396915a07a9a5a7a954316970298a96970aa9691aa136087880788729886702882a80987a8367088870829886702882a887a8341608788708298867088870829881608870888678870888641702882a8870288288817088870888417a87a817088872888723965a41a910a99a5341607aa9a916047293982987298890a994a610a99a34106572939829872988a99106457888839a996410a991075a6882a8994a10a992543969a39691a9396941a910a9954316970a999691a9316078890729889961702a898917a8934160789907298899160890899416702a8987a896107889910899047329150688684398860880885608808439886808862150469884a80848850469884a8088150847888088508478880882150aa0458884a850aa04884a81504884a80885084a80882139695087890883969508789088135688865885883568886588588731295882986215888188215885881882139698396981388388473295160890488991068899265104a8991048899510a99104a89956104788899104a8996108991089923969510789991089953618918961891893168896189189732951898265885189189658858823969588358858840573294160880853988650888085881680886808862410569885a850698a810858808841058857888508788810880882410aa0aa10548885a805885a8410578885a805885a810885088823969410878975a891088789346188188168886148848841881887329188621881882418881882396918831886885732914068539889068899264105a8991058899410a99105a89964105788899108994105a8991089923969410789991089914308968838688973291488962189189214889189239691891388904573291886128828821881882396918818873868823988573868821888788547329189261891896189189239691893868873298288239884732982882398873888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881152.mids PN4.CrossLeaf.Archive.CrossStrict4881152.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881152.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881408.mids PN4.CrossLeaf.Archive.CrossStrict4881408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881408.numeric) 0 231))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1009 262)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block60 PN4.Local.CapBoxData.ok60 534 128)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10970
namespace PN4.BankArchive.Chunk10971
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11913249; DFS class starts [4881639, 1012983, 62102]; lengths [454, 125, 19]. -/
def input : Box := [(12288,14336),(8960,10240),(1024,2048),(-1280,0),(0,2048),(0,2048),(-2368,0),(0,1184)]
private def inputKey : Nat := 31040410952532925146612808254542500814978572809611578576659715590429039685632
private noncomputable def shape : Shape := (BankGlue.unpackShape 1195 0x654076923594918849591883594985949823695949869594983698698769235949189594918935918959498269359199594983695986980746923188188388692388824693886983887463298298235885189838826938869826399438883884075639298234881883886928826399538883887563929923189418983886389238882569388698538880763894528888269887563884288868825688885407235461072888723818888072888723888810273888827a882073888a708881608788028827888608788208788846108788088102882788802882788816088088608820888456107269a8872a8288702a82a82088810aa7a2a86107887258888708288288107887a872a881560788724888807887a86087880885670824888288708a8670888728885436188188176888768883681881688688364881884168868818825473691881698698917368868887388814736886888738887368848848875488188872534610723888899102a89961078899102788899416072a828890a99610724888899107a89934160890278889916089089941607258888907a89961089910899543618918917688893618918916889361891891468889254173698698991738688891473888388975418981895880724135688865885883568886588588138838841388388824158838888724356189189189561891896189189358858845388388824536888388884072536418881488488641881884188188318868853688188825368876888887253146888914688688913889513889825138898588072453868888488248887254386888858825888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881408.mids PN4.CrossLeaf.Archive.CrossStrict4881408.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881408.numeric) 231 25) (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881664.mids PN4.CrossLeaf.Archive.CrossStrict4881664.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881664.numeric) 0 256) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881920.mids PN4.CrossLeaf.Archive.CrossStrict4881920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881920.numeric) 0 173)))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1271 125)
private noncomputable def capPart : Key.Checked := (Key.cap PN4.Local.CapBoxData.block60 PN4.Local.CapBoxData.ok60 662 19)
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10971
namespace PN4.BankArchive.Chunk10972
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11914444; DFS class starts [4882093, 1013108, 62121]; lengths [188, 134, 0]. -/
def input : Box := [(12288,14336),(7680,10240),(0,2048),(-2560,0),(0,2048),(0,2048),(-2368,0),(1184,2368)]
private def inputKey : Nat := 33132389797807386099196949381167979368961031228479259673965696902721641148416
private noncomputable def shape : Shape := (BankGlue.unpackShape 643 0x2145396907214959688495963993991495984959897214959399495939914959849598939690725168846839968818851888975214884683996881882188893969507421588539968818821888974215885399399188218889074251888889745288889396954702594913993997591498498925914939995917498999072415399399399188417888897425399399578882399894072539939957188889752143993999189218989072451888848897524399888913645907887895078878808845702982989702982988507298872988088654970288288088470238982389808870888457021878982187898970288885702882888708885364907887884702982989702982980886497023898238980884702759898275989897028828883640788788088407298872988087886470238982589808807887884708288870888)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4881920.mids PN4.CrossLeaf.Archive.CrossStrict4881920.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4881920.numeric) 173 83) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882176.mids PN4.CrossLeaf.Archive.CrossStrict4882176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882176.numeric) 0 105))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1396 134)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10972
namespace PN4.BankArchive.Chunk10973
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11915087; DFS class starts [4882281, 1013242, 62121]; lengths [206, 180, 0]. -/
def input : Box := [(14336,16384),(7680,10240),(0,2048),(-2560,0),(0,2048),(0,2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192839432495422116337718313642100263385927879276047240296448
private noncomputable def shape : Shape := (BankGlue.unpackShape 771 0x730295416729139892908939729618908929891647298878839742988298941675298858839729829891678873988996052416971035985949899120399930899991694710388992189389718928894176921038498993189189269318918936988917426818968828824698889214695713889301899973883896954718988788941756388238886882569888917546888828899205417103452968829829588625418984884588588245189189518984518985889921039694588588991043588569883858899914713029890268868899210398991089971382889218918994157103298628828899201396989901899701688992018990899174510388990895189845218988588990541721043588588385889910488992104889918991724108998418982418988941725018990895089825089889172458888899205396941721049598991049899991742189828899396941752018998288991754888999504136972989697218989913687886788788991036488478886478884788899)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882176.mids PN4.CrossLeaf.Archive.CrossStrict4882176.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882176.numeric) 105 151) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882432.mids PN4.CrossLeaf.Archive.CrossStrict4882432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882432.numeric) 0 55))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1530 180)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10973
namespace PN4.BankArchive.Chunk10974
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11915858; DFS class starts [4882487, 1013422, 62121]; lengths [204, 55, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(2048,4096),(0,2048),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532192839432495467788960783191812376101709941459140672785248256
private noncomputable def shape : Shape := (BankGlue.unpackShape 517 0x0471329560880488488608808862504691888469788804698848850478884788808825047182881888471838828880478884788850478884788808832956088047888439886088088625046978884697888046988469885047888478880882504738688288847382882888045788884578888504788847888088213969507897890883969507897890881365885886588588365885088865088857888713296886258858825888329588625885882588588213969839695881386883688688473029156886889926015469888990154738888478889960154888990154888992396901588990136886889973129089926158891089916808992391695889318915889)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882432.mids PN4.CrossLeaf.Archive.CrossStrict4882432.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882432.numeric) 55 201) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882688.mids PN4.CrossLeaf.Archive.CrossStrict4882688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882688.numeric) 0 3))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1710 55)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10974
namespace PN4.BankArchive.Chunk10975
open Certificate BankGlue
attribute [local irreducible] BoxSafe
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/- Original byte 11916375; DFS class starts [4882691, 1013477, 62121]; lengths [289, 87, 0]. -/
def input : Box := [(12288,16384),(7680,10240),(0,2048),(-2560,0),(0,4096),(2048,4096),(-2368,0),(0,2368)]
private def inputKey : Nat := 33132357877230532193035594917853975291443949258915905515401085983400837279744
private noncomputable def shape : Shape := (BankGlue.unpackShape 751 0x4057312946088053988578886088088294608588053988578886088088612405691888569788805885884057888578880882405697888569788805698856988405788857888088214057183881888571868828880547888857888405738688288857318968821898788054788885748888140758885788808840578885788808821639939407897890883969407897588908831648848864884088861478884088814884088873162982982968488612488488248848821488408881488488239691488488138688368868875310294688688996201456988899104889921045768888578889910458889916308920898329089208908995213969048899103488688992163993908991038899075416329828832982088832968862882088816388388329868846138838831882886188388542163993983969813883868821688398188421688398386882188875431298926189189618918931892688189416388388913889542396918913889239698824189841898)
private noncomputable def strictPart : Key.Checked := (Key.append (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882688.mids PN4.CrossLeaf.Archive.CrossStrict4882688.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882688.numeric) 3 253) (Key.strict 256 PN4.CrossLeaf.Archive.CrossStrict4882944.mids PN4.CrossLeaf.Archive.CrossStrict4882944.widths (PN4.CrossLeaf.Full.checkModel_safe PN4.CrossLeaf.Archive.CrossStrict4882944.numeric) 0 36))
private noncomputable def domainPart : Key.Checked := (Key.domain PN4.Certificate.Domain.DomainBlock00494.records PN4.Certificate.Domain.DomainBlock00494.all_ok 1765 87)
private noncomputable def capPart : Key.Checked := Key.empty
theorem safe : BoxSafe input := by
  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel
  rw [←eq]
  exact Key.cover shape inputKey strictPart domainPart capPart
    (by unfold Key.Good; decide +kernel) (by decide +kernel)
#print axioms safe
end PN4.BankArchive.Chunk10975
