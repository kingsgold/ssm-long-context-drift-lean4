# Deliver the same packet over the Colab stdout transport.
import base64
import zlib
for line in (destination/'budget-events.txt').read_text().splitlines():
    if line.startswith('packet '):
        builtins.print('S09:'+line)
artifact=destination/'extra-results.json'
if artifact.exists():
    encoded=base64.b64encode(zlib.compress(artifact.read_bytes(),9)).decode()
    for pos in range(0,len(encoded),600):
        builtins.print('S09:extra',pos//600,encoded[pos:pos+600])
builtins.print('S09:verdict '+json.dumps(verdict),flush=True)
