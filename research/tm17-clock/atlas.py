"""Emit an offline, mobile-friendly index from the Lean certificate packets."""
import json, re
from pathlib import Path
from itertools import product
states='ABCDEFGHIJKLMNOPQ'
moves=['---']+[''.join(m) for m in product('01','LR',states)]
src=Path('src/Thirty.lean').read_text()
packets=dict(zip('DIKQ',[int(x,16) for x in re.findall(r'0x[0-9a-f]+',src)],strict=True))
def predict(m,s):
    if s in 'AO':
        t,kind=predict(m,{'A':'I','O':'D'}[s])
        return (None if t is None else t-1),kind
    if s not in 'DIKQ': return None,0
    if m=='---':return {'D':2,'I':5,'K':3,'Q':0}[s],1
    code=(packets[s]>>(16*(moves.index(m)-1)))%65536
    if code%2:return code//2,1
    if code:return None,2
    n={'0LB':2,'0LG':3,'0LK':3,'0RB':3,'1LM':3,'1LL':5}.get(m,4)
    return None,n+1
data={s:[predict(m,s) for m in moves] for s in states}
hits=sorted(((t,s,m)for s in states for m,(t,k)in zip(moves,data[s])if t is not None),reverse=True)
observed=sorted(((int(a[3]),a[2],a[1]) for a in map(str.split,Path('logs/probe.log').read_text().splitlines()) if a[0]=='stop'),reverse=True)
assert hits==observed and len(hits)==53 and hits[0]==(1509,'K','0RG')
rows=''.join(f'<tr><td>{s}</td><td>{m}</td><td>{t:,}</td></tr>' for t,s,m in hits)
print("""<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Recover17 空带运行查询</title>
<style>
*{box-sizing:border-box}body{background:#f5f5ef;color:#112d32;font:16px/1.65 system-ui,sans-serif;margin:0}main{max-width:690px;padding:24px 18px 52px;margin:auto}
small,.foot{font-size:13px;letter-spacing:.04em;color:#526669}h1{margin:.2em 0 .55em;font-size:clamp(24px,6vw,34px);line-height:1.3}p{margin:10px 0}
.kpis,form{display:flex;gap:8px}.kpis div,label{flex:1;min-width:0}.kpis div{border-top:3px solid #0d6766;padding:6px 0;font-size:14px}
b{display:block;font-size:clamp(24px,6vw,30px);font-weight:650;font-variant-numeric:tabular-nums}section,details{background:white;margin:17px 0;border-radius:16px;border:1px solid #d4deda;padding:18px}
select{display:block;width:100%;font:600 18px ui-monospace,monospace;border-radius:9px;border:1px solid #9baeb1;color:#173c40;padding:10px;background:#fafdfd;margin-top:6px}
#box{border-radius:10px;padding:12px 14px;margin-top:16px;background:#e6f5ef;color:#0c5349}
#box.stop{background:#fff0da;color:#704113}#box b{font-size:22px;line-height:1.4}#box p{font-size:15px;margin:6px 0 0}
summary{font-weight:600;cursor:pointer}table{width:100%;font-variant-numeric:tabular-nums;margin-top:12px;border-collapse:collapse}td,th{text-align:left;padding:7px;border-bottom:1px solid #e1ebe7}td:last-child,th:last-child{text-align:right}a{color:#005a61}code{overflow-wrap:anywhere;font-size:14px;display:block;margin-top:12px}
</style></head><body><main><small>图灵机研究　/　R76　·　Lean 4</small>
<h1>Recover17 空带运行查询</h1>
<div class="kpis"><div><b>1,173</b>初态与动作组合</div><div><b>53</b>停机</div><div><b>1,120</b>永不停机</div></div>
<p>固定其余 33 格。选择原表初态和 Q 读 0 的动作，查看该组合从全零纸带出发的结果。</p>
<section><form><label>初态<select id="st">""")
for s in states: print('<option'+(' selected' if s=='K' else '')+'>'+s+'</option>')
print('</select></label><label>Q0 动作<select id="mv">')
for m in moves: print('<option'+(' selected' if m=='0RG' else '')+'>'+m+'</option>')
print("""</select></label></form>
<div id="box" class="stop" aria-live="polite"><b id="result">1,509 步停机</b><p id="why">K 和 0RG 是唯一达到最长停机时间的组合。</p></div>
<p class="foot">示例 0RG 表示写 0、右移并转到 G。--- 表示遇到该格立即停机，停机格本身不计步。</p>
</section>
<p><strong>这组表不能靠提前停机解决官网题目。</strong> 官网上界要求反例 n ≤ 2t+4。4 至 8,190 的偶数都有素数分解，所以合规的停机至少要走 4,094 步。这里全部停机都发生在 1,509 步以内。</p>
<details><summary>全部 53 种停机组合</summary><table><thead><tr><th>初态</th><th>Q0</th><th>步数</th></tr></thead><tbody>"""+rows+"""</tbody></table></details>
<details><summary>原始转移表</summary><p>按 A 至 Q 排列，每行先读 0 后读 1。Q0 用三个问号标出。选定起态后可交换状态编号，使该起态对应 0。</p><code>"""+Path('../tm17-recover/label.txt').read_text().strip().replace('---','???')+"""</code></details>
<p class="foot">判定依据为 Lean 的全时刻定理。独立模拟只作交叉核对。此结果只涉及 Recover17 家族，17 态搜索和强哥德巴赫猜想仍未解决。</p>
<a href="https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm17-clock">证明与复验</a>　<a href="https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484">官方讨论</a>
<p class="foot">改编自 skayla2007 与 OpenAI Codex 的试除构造。来源与署名见研究包中的 NOTICE。页面查询支持离线使用，以上两个链接需要联网。</p>
</main><script>
const entries="""+json.dumps(data,separators=(',',':'))+""";
const get=id=>document.getElementById(id),st=get('st'),mv=get('mv');
function show(){
  const [t,k]=entries[st.value][mv.selectedIndex];
  get('box').className=t===null?'':'stop';
  get('result').textContent=t===null?'永不停机':t.toLocaleString('en-US')+' 步停机';
  const delay=st.value==='A'?'I 从空带走一步后进入这个起点。':st.value==='O'?'D 从空带走一步后进入这个起点。':'';
  const detail=t!==null?(t===1509?'这是唯一达到最长停机时间的组合。':'该时刻满足 2t+4 = '+(2*t+4).toLocaleString('en-US')+'，此前的偶数均有分解。'):
      k===0?'有限步后持续向空白侧移动。':k===2?'机器反复执行已验证的带段，运行不依赖带段外的尾串。':'进入增长阶段后，每轮返回 Q0 时，连续的 1 增加 '+(k-1)+' 格。';
  get('why').textContent=delay+detail;
}
st.onchange=show;mv.onchange=show;show();
</script></body></html>""")
