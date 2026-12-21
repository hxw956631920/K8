using UnityEngine;
using System.Collections.Generic;
using static UnityEngine.Mathf;
public class Form {
 List<Vector3> v=new List<Vector3>(); List<int> ix=new List<int>(); List<Color32> colors=new List<Color32>();
 public static Vector3 P(float x,float y,float z)=>new Vector3(x,y,z);
 public void Face(Vector3 a,Vector3 b,Vector3 c,Vector3 d,int col,byte alpha=255){
 int k=v.Count;v.Add(a);v.Add(b);v.Add(c);v.Add(d);
 Color32 color=new Color32((byte)(col>>16),(byte)(col>>8),(byte)col,alpha);
 for(int i=0;i<4;i++)colors.Add(color);
 ix.Add(k);ix.Add(k+1);ix.Add(k+2);ix.Add(k);ix.Add(k+2);ix.Add(k+3);
 }
 public void Rod(Vector3 a,Vector3 b,float r,int col,float end=-1,int sides=6){
 if(end<0)end=r;
 Vector3 t=(b-a).normalized, x=Vector3.Cross(t,Abs(t.y)>.95f?Vector3.forward:Vector3.up).normalized,y=Vector3.Cross(t,x);
 Vector3 u=x;
 for(int j=1;j<=sides;j++){
 float h=2*PI*j/sides;
 Vector3 w=x*Cos(h)+y*Sin(h);
 Face(a+r*u,a+r*w,b+end*w,b+end*u,col);
 Face(b,b+end*u,b+end*w,b,col);Face(a,a+r*w,a+r*u,a,col);
 u=w;
 }}
 public void Box(float x,float y,float z,float w,float h,float l,int c,byte alpha=255){
 Vector3 a=P(x-w/2,y-h/2,z-l/2),r=P(w,0,0),t=P(0,h,0),f=P(0,0,l);
 Face(a,a+t,a+t+r,a+r,c,alpha);a+=f;Face(a,a+r,a+r+t,a+t,c,alpha);a-=f;
 Face(a,a+f,a+f+t,a+t,c,alpha);a+=r;Face(a,a+t,a+t+f,a+f,c,alpha);a-=r;
 Face(a,a+r,a+r+f,a+f,c,alpha);a+=t;Face(a,a+f,a+f+r,a+r,c,alpha);
 }
 public Mesh Finish(string name){
 Mesh m=new Mesh(){name=name,indexFormat=UnityEngine.Rendering.IndexFormat.UInt32};
 m.SetVertices(v);m.SetColors(colors);m.SetTriangles(ix,0);m.RecalculateNormals();m.RecalculateBounds();return m;
 }
}
