using UnityEngine;
using static UnityEngine.Mathf;
using static Form;
public static class Art {
 const int gold=0xf2b549,red=0xae3422,wood=0x613929,ink=0x263841,cream=0xffdfa3;
 static void Roof(Form m,float y,float w,float l,int color){
 for(int s=-1;s<=1;s+=2)for(int j=0;j<8;j++){
 float a=l*(j/8f-.5f),b=a+l/8;
 Vector3 pt(float z,float q)=>P(s*w*.5f*q,y+w*(.165f*(1-q)*(1-q)+.04f*Pow(2*z/l,6)),z);
 for(int i=0;i<3;i++)m.Face(pt(a,i/3f),pt(b,i/3f),pt(b,(i+1)/3f),pt(a,(i+1)/3f),color);
 m.Rod(pt(a,1),pt(b,1),.068f,gold);m.Rod(pt(a,0),pt(b,0),.075f,gold);
 }}
 public static Mesh Boat(int levels,bool palace){
 var m=new Form();float w=palace?14.75f:6,l=palace?59:22,deck=palace?2.25f:1.22f;
 for(int j=0;j<20;j++){
 Vector3 H(int i,int s,float height){float t=i*.1f-1;
 return P(s*w*.5f*(1-.82f*Pow(t,6))*(.82f+.18f*height),-.35f+height*(deck+.35f+.065f*l*Pow(t,8)),t*l*.5f);}
 foreach(int s in new[]{-1,1}){
 for(int k=0;k<5;k++)m.Face(H(j,s,k*.2f),H(j+1,s,k*.2f),H(j+1,s,(k+1)*.2f),H(j,s,(k+1)*.2f),k==4?red:k%2==0?0x56302a:wood);
 m.Rod(H(j,s,1),H(j+1,s,1),.092f,gold);
 m.Rod(H(j,s,.76f),H(j+1,s,.76f),.046f,gold);
 if(j==0||j==19){int u=j==0?0:20;m.Face(H(u,-1,0),H(u,1,0),H(u,1,1),H(u,-1,1),wood);}
 }
 m.Face(H(j,-1,1),H(j+1,-1,1),H(j+1,1,1),H(j,1,1),0xae7143);
 }
 float h=palace?2.52f:1.96f;
 for(int i=0;i<levels;i++){
 float y=deck+h*i,b=w*(1-i*.074f),d=l*(.69f-i*.079f);
 m.Box(0,y,0,b,.19f,d,0xb36739);
 m.Box(0,y+h*.5f,0,b*.68f,h,d*.72f,i%2==0?0xf6c77c:0xe5ae63);
 for(int s=-1;s<=1;s+=2){
 for(int a=0;a<=10;a++){
 float z=d*(a*.1f-.5f);
 m.Box(s*b*.48f,y+.48f,z,.114f,.97f,.114f,red);
 if(a%2==0)m.Box(s*b*.41f,y+h*.47f,z,.19f,h*.94f,.19f,red);
 if(a>0&&a<10)m.Box(s*b*.34f,y+1.2f,z*.76f,.125f,1.19f,d*.045f,ink);
 }
 for(int a=-4;a<=4;a++){
 m.Box(a*b*.12f,y+.48f,s*d*.5f,.112f,.96f,.112f,red);
 if(a%2==0)m.Box(a*b*.106f,y+h*.5f,s*d*.47f,.17f,h,.17f,red);
 }
 for(float t=.39f;t<1;t+=.46f){
 m.Box(s*b*.48f,y+t,0,.106f,.085f,d,gold);
 m.Box(0,y+t,s*d*.5f,b,.085f,.113f,gold);}
 }
 if(i==levels-1)Roof(m,y+h-.34f,b*1.11f,d*1.09f,levels>=3?0x295455:ink);else m.Box(0,y+h-.23f,0,b*1.04f,.25f,d*1.01f,0x295455);
 }
 for(int s=-1;s<=1;s+=2){
 var a=P(s*w*.26f,deck,l*.37f);var t=a+Vector3.up*(palace?9:4);
 m.Rod(a,t,.077f,wood);m.Rod(t,t+Vector3.up*.34f,.14f,gold,.01f);
 for(int k=0;k<9;k++){
 Vector3 F(int i,float o)=>t+P(.24f*Sin(i*1.2f),-.26f-i*.038f-o*(1.5f-.106f*i),-.43f*i);
 m.Face(F(k,0),F(k,1),F(k+1,1),F(k+1,0),k==1?gold:0xdf3920);
 }}
 if(palace){
 for(int i=0;i<12;i++){
 Vector3 A(int k)=>P(0,5+k*.36f,27+k*.28f+.78f*Sin(k*.5f));
 m.Rod(A(i),A(i+1),.69f,i%2==0?gold:0xd58928,.69f,10);}
 m.Box(0,9.41f,31.16f,1.86f,1.53f,2.1f,gold);m.Box(0,9.21f,32.7f,1.48f,.62f,1.89f,gold);m.Box(0,8.66f,32.5f,1.44f,.31f,1.64f,red);
 foreach(int s in new[]{-1,1}){
 m.Rod(P(s*.62f,10,30.9f),P(s*1.37f,11.7f,29.6f),.215f,gold,.035f);
 m.Rod(P(s*.92f,9.63f,31.6f),P(s*1.06f,9.63f,31.6f),.25f,ink);
 m.Rod(P(s*.65f,9.34f,33),P(s*2.63f,9.79f,32.1f),.095f,gold,.025f);}
 }
 return m.Finish("Vessel "+levels);
 }
}
