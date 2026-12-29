"""Verify the target inventory of a Lean ndjson 3.1.0 export.

Does not typecheck. Use a checker on the same stream. Local expression
indices identify the types and proof terms within that SHA-256 digest only.
"""
import gzip,hashlib,json,sys
from pathlib import Path
def inspect(path,names):
    wanted=Path(names).read_text().split()
    if not wanted or len(set(wanted))!=len(wanted):
        raise ValueError('Missing or duplicate requested name')
    targets=set(wanted)
    found={}
    digest=hashlib.sha256()
    namespace={0:''}
    axioms=[]
    metadata=None
    size=0
    rows=0
    with (gzip.open if str(path).endswith('.gz') else open)(path,'rb') as f:
        for i,row in enumerate(f,1):
            rows+=1
            size+=len(row)
            digest.update(row)
            if i==1:
                metadata=json.loads(row)['meta']
                if metadata['format']['version']!='3.1.0': raise ValueError('Unexpected format')
            elif b'"in":' in row:
                obj=json.loads(row)
                if 'in' not in obj: continue
                d=obj.get('str',obj.get('num'))
                p=namespace[d['pre']]
                s=str(d['str'] if 'str' in d else d['i'])
                if obj['in'] in namespace:raise ValueError('Duplicate index')
                namespace[obj['in']]=p+'.'+s if p else s
            elif row.startswith((b'{"thm":',b'{"axiom":',b'{"def":',b'{"opaque":')):
                obj=json.loads(row)
                if 'axiom' in obj:
                    axioms.append(namespace[obj['axiom']['name']])
                for kind in ('thm','def','opaque'):
                    if kind not in obj: continue
                    info=obj[kind]
                    name=namespace[info['name']]
                    if name in targets:
                        if name in found:raise ValueError('Duplicate '+name)
                        if kind!='thm':
                            raise ValueError('Unexpected target kind '+kind+' for '+name)
                        found[name]=dict(kind=kind,line=i,type=info['type'])
                        found[name]['proof' if kind=='thm' else 'value']=info['value']
    bad=set(axioms)-{'propext','Classical.choice','Quot.sound'}
    if targets-set(found) or bad:
        raise ValueError(f'Missing {targets-set(found)}, unexpected axioms {bad}')
    return dict(sha256=digest.hexdigest(),uncompressed_bytes=size,rows=rows,meta=metadata,
        axioms=sorted(axioms),target_count=len(found),targets={n:found[n] for n in wanted})
if __name__=='__main__':
    print(json.dumps(inspect(*sys.argv[1:]),indent=2,ensure_ascii=False))
