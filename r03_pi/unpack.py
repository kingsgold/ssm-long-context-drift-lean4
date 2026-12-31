"""Offline transport checks. Retain original event streams and all attempts."""
import base64
import json
import sys
from pathlib import Path
import zlib


def unpack(run):
    fields=[]
    n=None
    for row in (run/'events.txt').read_text().splitlines():
        if row.startswith('packet '):
            _,i,payload = row.split()
            if len(fields)!=int(i):
                raise ValueError('missing packet')
            fields.append(payload)
        if row.startswith('stage complete '):
            n = int(row.split()[-1])
    blob=''.join(fields)
    if not n or len(blob)!=n:
        raise ValueError('incomplete packet')
    return json.loads(zlib.decompress(base64.b64decode(blob,validate=True)))


def extra_output(run):
    blob=[]
    verdict=None
    for s in (run/'events.txt').read_text().splitlines():
        if s.startswith('verdict '):
            verdict=json.loads(s[8:])
        if s.startswith('extra '):
            _,idx,data=s.split()
            if int(idx)!=len(blob):
                raise ValueError('missing extra chunk')
            blob.append(data)
    if blob:
        dest=run/'output'
        dest.mkdir(exist_ok=True)
        with (dest/'extra-results.json').open('xb') as f:
            f.write(zlib.decompress(base64.b64decode(''.join(blob),validate=True)))
    return verdict


if __name__=='__main__':
    run=Path('runs')/sys.argv[1]
    data=unpack(run)
    with (run/'results.json').open('x') as dest:
        json.dump(data,dest,allow_nan=False,indent=1)
    if 'model' in data:
        print({k:v for k,v in data.items() if k not in ('packet','revision','rows')})
        for r in data['rows']:
            if r[2]==1048576: print(r)
    else:
        for fmt in ['bf16','fp16']:
            obj=data[fmt]
            print(fmt, obj['checked'])
            for r in obj['curve']:
                if r['cap'] in ([64,96,127,128] if fmt=='bf16' else [8,12,15,16]):
                    print({k:v for k,v in r.items() if k!='runs'})
