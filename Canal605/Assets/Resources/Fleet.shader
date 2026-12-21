Shader "Canal/Dawn" {
SubShader {Pass {
Cull Off
CGPROGRAM
#pragma vertex vert
#pragma fragment frag
#pragma multi_compile_instancing
#include "UnityCG.cginc"
struct App {float4 vertex:POSITION;float3 normal:NORMAL;float4 color:COLOR;UNITY_VERTEX_INPUT_INSTANCE_ID};
struct V {float4 clip:SV_POSITION;float3 pos:TEXCOORD0;float4 c:COLOR;};
float _Sail;
V vert(App i){
 UNITY_SETUP_INSTANCE_ID(i);
 V o; float3 p=mul(unity_ObjectToWorld,i.vertex).xyz;
 float3 n=UnityObjectToWorldNormal(i.normal);
 o.c=i.color;
 float light=max(0,dot(n,normalize(float3(-.52,.78,-.35))));
 o.c.rgb*=float3(.60,.63,.68)+light*float3(.56,.49,.37)+n.y*.07;
 o.pos=p;o.clip=UnityWorldToClipPos(p);return o;
}
float4 frag(V i):SV_Target{
 float3 d=i.pos-_WorldSpaceCameraPos; float dist=length(d); d=normalize(d);
 float3 haze=float3(.93,.82,.65);
 float3 c=i.c.rgb;
 if(i.c.a<.1){
 float2 u=i.pos.xz;u.y+=_Sail;
 float w=sin(u.y*7+sin(u.x*1.5)+1.1*sin(u.x*.8+u.y*1.7))+sin(13*u.y+.7*u.x+sin(u.x*2));
 float fres=pow(1-saturate(-d.y),4);
 c=lerp(float3(.16,.39,.39),float3(.77,.79,.68),fres*.88)+w*.023;
 c+=smoothstep(1.81,2.,w)*float3(.29,.23,.15)*(.25+fres);
 }
 if(i.c.a>.2 && i.c.a<.4){
 float s=dot(d,normalize(float3(.38,.16,-1)));
 return float4(lerp(haze,float3(.32,.58,.72),saturate(d.y*1.8)) + float3(1,.67,.32)*(.28*pow(saturate(s),35)+smoothstep(.9994,.99965,s)),1);
 }
 float f=1-exp(-max(0,dist-35)*.00155);
 return float4(lerp(c,haze,f),1);
}
ENDCG
}}}
