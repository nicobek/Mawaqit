/* iPhone-style (Apple) emoji: swaps system emoji for bundled Apple images */
(function(){
var SET=new Set(["1f194", "1f195", "1f1ec-1f1e7", "1f1f7-1f1fa", "1f1f8-1f1e6", "1f1f9-1f1ef", "1f1fa-1f1ff", "1f305", "1f307", "1f30c", "1f30d", "1f310", "1f319", "1f31f", "1f324-fe0f", "1f331", "1f37d-fe0f", "1f381", "1f389", "1f3a8", "1f3ac", "1f3c1", "1f3c5", "1f3c6", "1f3d9-fe0f", "1f3e0", "1f3f3-fe0f", "1f3f7-fe0f", "1f411", "1f441-fe0f", "1f446", "1f447", "1f44b", "1f44c", "1f451", "1f464", "1f465", "1f468-200d-1f469-200d-1f467", "1f468-200d-1f4bb", "1f46e", "1f48e", "1f494", "1f49d", "1f4a4", "1f4ac", "1f4ad", "1f4af", "1f4b0", "1f4b3", "1f4be", "1f4c4", "1f4c5", "1f4c6", "1f4c8", "1f4ca", "1f4cb", "1f4cc", "1f4cd", "1f4ce", "1f4cf", "1f4d6", "1f4da", "1f4dc", "1f4dd", "1f4e2", "1f4e3", "1f4e4", "1f4e8", "1f4e9", "1f4ec", "1f4f1", "1f4f2", "1f4ff", "1f501", "1f504", "1f507", "1f50a", "1f50c", "1f50e", "1f510", "1f511", "1f512", "1f514", "1f515", "1f516", "1f517", "1f518", "1f524", "1f525", "1f534", "1f53c", "1f53d", "1f54a-fe0f", "1f54b", "1f54c", "1f552", "1f553", "1f5a5-fe0f", "1f5bc-fe0f", "1f5c4-fe0f", "1f5d1-fe0f", "1f5d3-fe0f", "1f5fa-fe0f", "1f605", "1f614", "1f648", "1f64b", "1f64f", "1f680", "1f697", "1f6aa", "1f6ab", "1f6bf", "1f6e0-fe0f", "1f6e1-fe0f", "1f7e2", "1f7e8", "1f7e9", "1f90d", "1f916", "1f91d", "1f927", "1f932", "1f937", "1f947", "1f948", "1f949", "1f963", "1f9e0", "1f9e9", "1f9ea", "1f9ed", "1f9f1", "1f9f9", "1f9fe", "1fa7a", "1fa84", "1faaa", "2139-fe0f", "2194-fe0f", "2196-fe0f", "2197-fe0f", "2198-fe0f", "2199-fe0f", "21a9-fe0f", "21aa-fe0f", "231b", "23f0", "23f1-fe0f", "23f3", "23f8-fe0f", "23f9-fe0f", "25b6-fe0f", "25c0-fe0f", "2600-fe0f", "2626-fe0f", "264a", "267b-fe0f", "267e-fe0f", "2699-fe0f", "26a0-fe0f", "26d4", "26f0-fe0f", "2705", "2708-fe0f", "2709-fe0f", "270d-fe0f", "270f-fe0f", "2716-fe0f", "2728", "274c", "2753", "2757", "2795", "27a1-fe0f", "2934-fe0f", "2b05-fe0f", "2b06-fe0f", "2b07-fe0f", "2b1c", "2b50"]);
var RX=/(?:\p{Regional_Indicator}{2})|(?:[#*0-9]\uFE0F?\u20E3)|(?:\p{Extended_Pictographic}[\uFE0F\u{1F3FB}-\u{1F3FF}]?(?:\u200D\p{Extended_Pictographic}[\uFE0F\u{1F3FB}-\u{1F3FF}]?)*)/gu;
var SKIP={SCRIPT:1,STYLE:1,TEXTAREA:1,INPUT:1,OPTION:1,TITLE:1,NOSCRIPT:1,CANVAS:1};
var st=document.createElement("style");
st.textContent="img.emo{height:1.18em;width:1.18em;vertical-align:-0.2em;display:inline-block;margin:0 .03em;pointer-events:none;-webkit-user-drag:none;user-select:none}";
document.head.appendChild(st);
function nm(s){var c=Array.from(s).map(function(x){return x.codePointAt(0).toString(16)});
 var a=c.join("-"),b=c.filter(function(x){return x!=="fe0f"}).join("-"),d=b+"-fe0f";
 return SET.has(a)?a:SET.has(b)?b:SET.has(d)?d:null}
function textNode(n){
 var s=n.nodeValue; if(!s||s.length>20000) return;
 RX.lastIndex=0; if(!RX.test(s)) return;
 RX.lastIndex=0; var out=null,last=0,m;
 while((m=RX.exec(s))){
  var f=nm(m[0]); if(!f) continue;
  if(!out) out=document.createDocumentFragment();
  if(m.index>last) out.appendChild(document.createTextNode(s.slice(last,m.index)));
  var i=document.createElement("img"); i.className="emo"; i.alt=m[0]; i.draggable=false; i.src="/emoji/"+f+".png"; out.appendChild(i);
  last=m.index+m[0].length;
 }
 if(!out) return;
 if(last<s.length) out.appendChild(document.createTextNode(s.slice(last)));
 n.parentNode.replaceChild(out,n);
}
function walk(n){
 if(n.nodeType===3){ if(n.parentNode&&!SKIP[n.parentNode.nodeName]) textNode(n); return }
 if(n.nodeType!==1||SKIP[n.nodeName]||(n.classList&&n.classList.contains("noemo"))) return;
 var w=document.createTreeWalker(n,NodeFilter.SHOW_TEXT,null),a=[],x;
 while((x=w.nextNode())){ var p=x.parentNode; if(p&&!SKIP[p.nodeName]&&!(p.closest&&p.closest(".noemo"))) a.push(x) }
 a.forEach(textNode);
}
var mo=new MutationObserver(function(ms){
 mo.disconnect();
 try{ ms.forEach(function(m){
   if(m.type==="characterData"){ walk(m.target) }
   else m.addedNodes.forEach(walk);
 }) }catch(e){}
 mo.observe(document.body,{childList:true,subtree:true,characterData:true});
});
function start(){ walk(document.body); mo.observe(document.body,{childList:true,subtree:true,characterData:true}) }
if(document.body) start(); else document.addEventListener("DOMContentLoaded",start);
})();
