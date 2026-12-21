using UnityEngine;
using System.IO;
using static UnityEngine.Mathf;
public static class Hauler {
 public static void Bake(Mesh[] meshes){
 for(int lod=0;lod<3;lod++){
 var file=Resources.Load<TextAsset>("Hauler"+lod);
 using var r=new BinaryReader(new MemoryStream(file.bytes));
 int n=r.ReadInt32(),faces=r.ReadInt32();
 Vector3[] src=new Vector3[n]; Color32[] col=new Color32[n];int[] idx=new int[faces*3];
 for(int i=0;i<n;i++)src[i]=Quaternion.Euler(0,39,0)*new Vector3(-r.ReadSingle(),r.ReadSingle(),r.ReadSingle())+new Vector3(.067f,0,-.134f);
 for(int i=0;i<n;i++)col[i]=new Color32(r.ReadByte(),r.ReadByte(),r.ReadByte(),255);
 for(int i=0;i<idx.Length;i+=3){idx[i]=r.ReadInt32();idx[i+2]=r.ReadInt32();idx[i+1]=r.ReadInt32();}
 for(int work=0;work<2;work++)for(int frame=0;frame<12;frame++){
 var p=new Vector3[n];
 float phase=frame*PI/6;
 for(int i=0;i<n;i++){
 Vector3 a=src[i];
 float up=SmoothStep(0,1,InverseLerp(.64f,1.28f,a.y));
 float leg=SmoothStep(0,1,InverseLerp(.82f,.13f,a.y));
 float side=Clamp((a.z-.03f)*6,-1,1);leg*=SmoothStep(0,1,InverseLerp(-.61f,-.41f,a.z));
 float step=.28f*Sin(phase)*side;
 float swing=Max(0,side*Cos(phase));
 a.z+=leg*(step-.78f*(a.z+.035f));
 a.y+=leg*.115f*swing+(1-leg)*.019f*Cos(2*phase);
 a.x+=.018f*Sin(phase)*(1-leg);
 if(work==1){
 var pivot=new Vector3(0,.82f,0);
 a=pivot+Quaternion.Euler(-18*up,0,0)*(a-pivot);
 }
 p[i]=a;
 }
 var mesh=new Mesh{name="Tripo / "+lod+" / "+frame,indexFormat=UnityEngine.Rendering.IndexFormat.UInt32};
 mesh.vertices=p;mesh.colors32=col;mesh.triangles=idx;mesh.RecalculateNormals();mesh.RecalculateBounds();
 meshes[20+lod*24+work*12+frame]=mesh;
 }
 Debug.Log($"Tripo {lod}: {n} vertices, {faces} faces");
 }
 }}
