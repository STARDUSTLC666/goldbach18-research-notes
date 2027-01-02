"""Classify a single A..P table against the blank Quick16 action trace."""
import argparse
import json
from pathlib import Path
import re
S = 'ABCDEFGHIJKLMNOP'
ROOT = Path(__file__).resolve().parent

def parse(text):
    rows = text.strip().split('_')
    if len(rows) != 16 or any(not re.fullmatch(r'(?:[01][LR][A-P]|---){2}',r) for r in rows):
        raise ValueError('Expected 16 rows A..P separated by underscores, e.g. 1LF1LG_... . Use --- for a hole.')
    return {(s,b): row[3*b:3*b+3] for s,row in zip(S,rows) for b in (0,1)}

def run(m, start, n, marks=()):
    tape, head, state = set(marks), 0, start
    for _ in range(n):
        t = m[state, int(head in tape)]
        if t == '---':
            return
        yield t[:2]
        (tape.add if t[0]=='1' else tape.discard)(head)
        head += 1 if t[1]=='R' else -1
        state = t[2]

def relabel(ref,m,start):
    image, todo = {'A':start}, ['A']
    for q in todo:
        for b in range(2):
            u, v = ref[q,b], m[image[q],b]
            if u[:2]!=v[:2]:
                return None
            if u[2] in image:
                if image[u[2]]!=v[2]:
                    return None
            else:
                if v[2] in image.values():
                    return None
                image[u[2]]=v[2]
                todo.append(u[2])
    if len(image)!=16:
        raise RuntimeError('Reference graph has unreachable states')
    return ''.join(image[q] for q in S)

def classify(text,start='A'):
    m = parse(text)
    word = (ROOT/'actions231.txt').read_text().split()
    seen = list(run(m,start,231))
    first = next((i for i in range(231) if i>=len(seen) or seen[i]!=word[i]),231)
    result = {'matching_actions_capped_at_231':first}
    if first<231:
        result.update(first_different_move=first+1,expected=word[first],
                      actual=seen[first] if first<len(seen) else 'halt')
    if first<230:
        return result
    models = (ROOT/'tables.txt').read_text().splitlines()
    for i,t in enumerate(models):
        route = relabel(parse(t),m,start)
        if route is None:
            continue
        result.update(model=i,canonical_A_to_P_map=route)
        if first==231:
            x = list(run(m,start,32,[-7,-6,-2,-1]))
            y = list(run(m,start,3,[-1]))
            bits = ''.join(x[k-1][0] for k in (3,4,31,32))+y[2][0]
            result.update(probe_bits=bits,all_tape_class={2:[2,3],3:[2,3],6:[6,7],7:[6,7]}.get(i,[i]))
        return result
    raise RuntimeError('Inconsistent reference files or simulator')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path,help='one table per nonempty line')
    parser.add_argument('--start',choices=S,default='A')
    args=parser.parse_args()
    for text in args.file.read_text(encoding='utf-8-sig').splitlines():
        if text.strip():
            print(json.dumps(classify(text,args.start)))
