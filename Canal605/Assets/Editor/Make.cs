using UnityEditor;
using UnityEditor.SceneManagement;
using UnityEngine;
public static class Make{
 [MenuItem("Fleet/Build macOS")]
 public static void Run(){
 var scene=EditorSceneManager.NewScene(NewSceneSetup.EmptyScene);
 var g=new GameObject("Imperial deck");g.AddComponent<Camera>();var c=g.AddComponent<Canal>();c.Populate();
 const string path="Assets/GrandCanal.unity";
 EditorSceneManager.SaveScene(scene,path);
 EditorBuildSettings.scenes=new[]{new EditorBuildSettingsScene(path,true)};
 PlayerSettings.fullScreenMode=FullScreenMode.Windowed;PlayerSettings.defaultScreenWidth=1280;PlayerSettings.defaultScreenHeight=720;PlayerSettings.productName="Canal605";PlayerSettings.companyName="Baldwey";
 PlayerSettings.SetArchitecture(BuildTargetGroup.Standalone,1);
 var r=BuildPipeline.BuildPlayer(new[]{path},"Build/Canal605.app",BuildTarget.StandaloneOSX,BuildOptions.None);
 if(r.summary.result!=UnityEditor.Build.Reporting.BuildResult.Succeeded)throw new System.Exception("Build failed");
 }}
