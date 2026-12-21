using UnityEngine;
using System.Collections.Generic;
using static UnityEngine.Mathf;
using static Form;
using UnityEngine.Rendering;
public class Canal:MonoBehaviour {
 public struct Unit {public Vector3 p; public int mesh,id; public Vector3 size; public Quaternion rot;}
 readonly List<Unit> fleet=new List<Unit>();
 int total,boats,onDuty;
 float tail,elapsed,yaw,pitch;
 bool paused,hide;
 Camera eye;
 Material mat;
 Mesh[] meshes=new Mesh[400];
 List<Matrix4x4>[] lists=new List<Matrix4x4>[400];
 Matrix4x4[] buffer=new Matrix4x4[1023];
 public void Populate(){fleet.Clear();total=boats=onDuty=0;
 void Add(int mesh,Vector3 pos,Vector3 scale,int id=0,Quaternion rot=default){
 fleet.Add(new Unit{mesh=mesh,p=pos,size=scale,id=id,rot=rot==default?Quaternion.identity:rot});
 }
 void Cable(Vector3 a,Vector3 b){
 Add(8,(a+b)*.5f,P(1,1,(b-a).magnitude),0,Quaternion.LookRotation(b-a));}
 void Group(int count,int crew,int shifts,int type,float size){
 for(int i=0;i<count;i++){
 int k=boats++;bool main=k<2;
 int sign=k%2==0?1:-1;
 float z=main?-k*225:-450-((k-2)/2)*61;
 tail=z;
 var pos=P(main?0:sign*13,0,z);
 Add(type,pos,Vector3.one*size);
 int n=crew/shifts/(main?2:1),lanes=main?3:CeilToInt(n/24f);
 for(int side=main?-1:sign;side<=(main?1:sign);side+=2){
 for(int a=0;a<lanes;a++){
 float x=side*(31.1f+a*1.13f);
 float start=z+(main?54:22)+a*.54f;
 int rows=(n+lanes-a-1)/lanes;
 var first=P(x+side*.20f,2.12f,start-.5f);
 Cable(pos+P(side*(main?6:2)*size,(main?3.7f:2)*size,(main?19:7)*size),first);
 Cable(first,first+Vector3.forward*(rows*1.49f));
 for(int shift=0;shift<shifts;shift++)for(int j=0;j<rows;j++){
 float height=.95f+(total*13%17)*.00625f;
 var p=P(x+side*shift*lanes*1.18f,.95f,start+j*1.49f+(shift>0?.27f*Sin(total):0));
 Add(20+(shift==0?0:120),p,Vector3.one*height,total++);
 if(shift==0)onDuty++;
 }
 }
 }
 }
 }
 Group(1,1080,3,0,1);Group(1,900,3,0,.89f);
 Group(9,200,2,1,1.37f);Group(36,200,2,2,1.23f);Group(96,120,2,2,1);
 Group(60,40,1,3,.77f);Group(52,40,1,1,1.21f);Group(120,30,1,1,1);
 Group(252,25,1,2,.96f);Group(656,20,1,3,.87f);Group(2000,15,1,3,.76f);
 // The guard craft use their own crews, separate from the 80,000.
 for(int i=0;i<2000;i++)Add(4,P(0,0,-360-i*49),Vector3.one*.66f);
 if(total!=80000)throw new System.Exception("Roster "+total);
 Debug.Log($"FLEET {total} working {onDuty} towed {boats} tail {tail}");
 }
 void Start(){
 Application.targetFrameRate=60;
 eye=GetComponent<Camera>();eye.nearClipPlane=.07f;eye.farClipPlane=3500;eye.fieldOfView=68;
 eye.clearFlags=CameraClearFlags.SolidColor;eye.backgroundColor=new Color(.93f,.82f,.65f);
 mat=new Material(Resources.Load<Shader>("Fleet")){enableInstancing=true};
 for(int i=0;i<400;i++)lists[i]=new List<Matrix4x4>();
 meshes[0]=Art.Boat(4,true);for(int i=1;i<=4;i++)meshes[i]=Art.Boat(4-i,false);
 var m=new Form();m.Box(0,0,0,.062f,.064f,1,0x63432b);meshes[8]=m.Finish("Hemp");
 m=new Form();m.Box(0,0,0,3900,3900,3900,0xffffff,76);meshes[9]=m.Finish("Sky");
 m=new Form();m.Box(0,-.26f,0,59,.52f,240,0,0);
 for(int s=-1;s<=1;s+=2){
 m.Box(35*s,.42f,0,11,1.06f,240,0xc9a568);
 m.Box(30*s,.45f,0,.97f,1.04f,240,0x8b775b);
 m.Box(816*s,.4f,0,1551,1,240,0x95a45e);
 }
 meshes[10]=m.Finish("Canal");
 m=new Form();
 for(int s=-1;s<=1;s+=2)for(int j=0;j<16;j++){
 float z=j*15-115,x=s*(44+5*Abs(Sin(j*7))),h=7+2*Cos(j);
 m.Rod(P(x,.8f,z),P(x,h,z),.48f,0x533f30,.27f);
 for(int t=-1;t<=1;t++){
 var a=P(x+t*2.44f,h+Cos(t*3)+.6f,z+t*1.54f);
 m.Rod(P(x,4,z),a,.19f,0x533f30,.09f);
 m.Rod(a-Vector3.up*2,a+Vector3.up*.64f,1.4f,0x4b693c,3.26f,9);
 m.Rod(a+Vector3.up*.64f,a+Vector3.up*3.2f,3.26f,0x748844,.59f,9);
 }
 for(int f=0;f<8;f++){float b=s*(40.5f+Abs(Sin(j+f))*2);
 m.Rod(P(b,.9f,z+f*2),P(b+.21f,1.44f+.22f*Cos(j+f),z+f*2),.58f,0x79893e,.09f,5);}
 if(j==0)m.Rod(P(355*s,-9,z),P(355*s,105,z),183,0x597471,11,11);
 }
 meshes[11]=m.Finish("Grove");
 m=new Form();m.Rod(P(.08f,0,-.05f),P(.08f,.005f,-.05f),.36f,0x92744a,-1,12);meshes[12]=m.Finish("Shadow");
 LoadPeople();Populate();View(1);
 if(System.Array.IndexOf(System.Environment.GetCommandLineArgs(),"-survey")>=0){Application.runInBackground=true;StartCoroutine(Survey());}
 }
 void LoadPeople(){ Hauler.Bake(meshes); }
 void View(int key){
 float z=Clamp(transform.position.z,tail,0);
 if(key==1)Set(P(3.24f,11.48f,11.79f),18,9);
 if(key==2)Set(P(3.24f,11.48f,-11.79f),169,10);
 if(key==3)Set(P(44,30,75),-151,17);
 if(key==4)Set(P(29.97f,2.43f,74),174,5);
 if(key==5)Set(P(0,47,z),180,18);
 if(key==6)Set(P(0,42,tail-80),0,11);
 eye.fieldOfView=68;
 }
 void Set(Vector3 p,float y,float v){transform.position=p;yaw=y;pitch=v;transform.rotation=Quaternion.Euler(v,y,0);}
 void Update(){
 for(int i=1;i<=6;i++)if(Input.GetKeyDown(KeyCode.Alpha0+i))View(i);
 if(Input.GetKeyDown(KeyCode.Space))paused=!paused;
 if(Input.GetKeyDown(KeyCode.H))hide=!hide;
 if(Input.GetKeyDown(KeyCode.Escape))Application.Quit();
 if(Input.GetMouseButton(1)||(Input.GetMouseButton(0)&&Input.mousePosition.y>78)){
 yaw+=Input.GetAxis("Mouse X")*2;pitch=Clamp(pitch-Input.GetAxis("Mouse Y")*2,-85,89);}
 eye.fieldOfView=Clamp(eye.fieldOfView-Input.mouseScrollDelta.y*2,22,92);
 float speed=Input.GetKey(KeyCode.LeftShift)?95:5;
 Vector3 p=transform.position+(transform.forward*Input.GetAxisRaw("Vertical")+transform.right*Input.GetAxisRaw("Horizontal")+Vector3.up*((Input.GetKey(KeyCode.E)?1:0)-(Input.GetKey(KeyCode.Q)?1:0)))*speed*Time.deltaTime;
 p.y=Clamp(p.y,1.4f,820);p.x=Clamp(p.x,-340,340);p.z=Clamp(p.z,tail-500,520);
 Set(p,yaw,pitch);if(!paused)elapsed+=Time.deltaTime;
 }
 void LateUpdate(){
 var cam=transform.position;float sail=elapsed*1.2f;
 Shader.SetGlobalFloat("_Sail",sail);
 lists[9].Add(Matrix4x4.Translate(cam));
 for(int i=-8;i<=8;i++){
 float z=240*(Round((cam.z+sail)/240)+i)-sail;
 lists[10].Add(Matrix4x4.Translate(P(0,0,z)));
 lists[11].Add(Matrix4x4.Translate(P(0,0,z)));}
 int frame=(int)(elapsed*11);
 for(int i=0;i<fleet.Count;i++){
 var u=fleet[i];float d=Abs(cam.z-u.p.z);if(d>1570)continue;
 int k=u.mesh;
 if(k>=20){
 float sq=(cam-u.p).sqrMagnitude;
 if(sq>1100*1100)continue;
 int lod=sq<18*18?0:(sq<112*112?1:2);
 k=20+lod*24+(k==20?0:12)+(frame+u.id*7%12)%12;
 if(sq<220*220)lists[12].Add(Matrix4x4.Translate(u.p+P(0,.013f,0)));
 }
 lists[k].Add(Matrix4x4.TRS(u.p,u.rot,u.size));
 }
 for(int k=0;k<400;k++){
 var list=lists[k];
 for(int j=0;j<list.Count;j+=1023){
 int n=Min(1023,list.Count-j);list.CopyTo(j,buffer,0,n);
 Graphics.DrawMeshInstanced(meshes[k],0,mat,buffer,n,null,ShadowCastingMode.Off,false,0,eye,LightProbeUsage.Off);}
 list.Clear();}
 }
 System.Collections.IEnumerator Survey(){
 hide=true;
 for(int i=1;i<=6;i++){
 View(i);yield return null;yield return new WaitForEndOfFrame();
 Texture2D t=ScreenCapture.CaptureScreenshotAsTexture();
 System.IO.File.WriteAllBytes(System.IO.Path.Combine(Application.dataPath,"../../../Preview/view"+i+".png"),t.EncodeToPNG());Destroy(t);}
 Application.Quit();}
 void OnGUI(){
 if(hide)return;
 float w=Screen.width;GUI.backgroundColor=new Color(.08f,.12f,.14f,.91f);
 GUI.Box(new Rect(14,14,370,64),"");
 GUI.Label(new Rect(27,22,360,24),$"SUI    /    605        {total:N0}  CREW     {boats+2000:N0}  SHIPS");
 GUI.Label(new Rect(27,47,354,25),$"DRAGON SHIP    {Abs(transform.position.z)/1000:F2} km     ALT    {transform.position.y:F1} m");
 GUI.Box(new Rect(0,Screen.height-72,w,72),"");
 GUI.Label(new Rect(21,Screen.height-67,w,23),"1  Bow     2  Aft     3  Aerial     4  Towpath     5  Convoy     6  Tail      |      Drag   WASD   Q/E   Shift   Space   H");
 float k=GUI.HorizontalSlider(new Rect(24,Screen.height-32,w-48,22),Clamp(transform.position.z,tail,0),0,tail);
 if(Abs(k-Clamp(transform.position.z,tail,0))>1)Set(P(0,51,k),180,16);
 }}
