# Read one uncompressed indexed GLB mesh and bake its albedo to clustered vertices.
from pathlib import Path
import struct,json,io
import numpy as np
from PIL import Image
src=Path('Source/Boatman.glb')
b=src.read_bytes()
n=struct.unpack_from('<I',b,12)[0]
g=json.loads(b[20:20+n])
data=memoryview(b)[28+n:]
print(g['nodes'][:2],g['materials'][0],g['meshes'][0]['primitives'][0])
def view(i):
 v=g['bufferViews'][i]; t=v.get('byteOffset',0)
 return data[t:t+v['byteLength']]
def read(i,size):
 a=g['accessors'][i];typ={5126:'<f4',5125:'<u4',5123:'<u2'}[a['componentType']]
 return np.frombuffer(view(a['bufferView']),typ,count=a['count']*size,offset=a.get('byteOffset',0)).reshape(-1,size)
pr=g['meshes'][0]['primitives'][0]
p=read(pr['attributes']['POSITION'],3).copy()
uv=read(pr['attributes']['TEXCOORD_0'],2)
f=read(pr['indices'],1).reshape(-1,3)
tx=g['materials'][pr.get('material',0)]['pbrMetallicRoughness']['baseColorTexture']['index']
im=np.array(Image.open(io.BytesIO(view(g['images'][g['textures'][tx]['source']]['bufferView']))).convert('RGB'))
c=im[(uv[:,1]*len(im)).astype(int)%len(im),(uv[:,0]*im.shape[1]).astype(int)%im.shape[1]]
print(p.min(0),p.max(0),im.shape)
p-=(p.min(0)+p.max(0))*.5
p[:,1]-=p[:,1].min()
p*=1.56/p[:,1].max()
for lod,res in enumerate((50,21,8)):
 q=np.floor((p+2)*res).astype(np.int32)
 key=q[:,0]+512*(q[:,1]+512*q[:,2])
 ids,inv=np.unique(key,return_inverse=True);inv=inv.ravel().astype(np.int32)
 ff=inv[f];i,j,k=ff.T
 ff=ff[(i!=j)&(i!=k)&(j!=k)]
 _,idx=np.unique(np.sort(ff,1),axis=0,return_index=True)
 ff=ff[idx]
 print('mesh',lod,len(ids),len(ff))
 count=np.bincount(inv)
 def cluster(array):
  return np.stack([np.bincount(inv,x)/count for x in array.T],1)
 with open('Assets/Resources/Hauler%d.bytes'%lod,'wb') as out:
  out.write(struct.pack('<ii',len(ids),len(ff)))
  out.write(cluster(p).astype('<f4').tobytes())
  out.write(cluster(c).astype('uint8').tobytes())
  out.write(ff.astype('<i4').tobytes())
