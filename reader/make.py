#!/usr/bin/env python3
"""Build a self-contained offline checker. The supplied data are already encoded."""
import hashlib
from pathlib import Path
import sys
import re

base = Path(__file__).resolve().parent
to = Path(sys.argv[1]) if len(sys.argv)>1 else base/'Check-theorem.html'
files = {
    'STYLE': 'tool/style.css', 'BANK':'bank.json', 'ENGINE':'tool/engine.js',
    'SERVICE':'tool/service.js', 'APP':'tool/app.js',
}
source = (base/'tool/reader.html').read_text(encoding='utf-8')
for slot,name in files.items():
    text=(base/name).read_text(encoding='utf-8').strip()
    if '</script' in text.lower() or '</style' in text.lower():
        sys.exit('Unsafe data terminator')
    tag='@'+slot+'@'
    if source.count(tag)!=1:
        sys.exit('Missing or repeated slot '+slot)
    source=source.replace(tag,text)
if re.search(r'@\w+@',source):
    sys.exit('Unfilled template marker')
if re.search(r'((?:href|src)\s*=\s*["\x27]https?:|fetch\(|XMLHttpRequest|WebSocket\()',source):
    sys.exit('Unexpected external request')
payload=source.encode('utf-8')
to.write_bytes(payload)
print(to.name,len(payload),'bytes')
print(hashlib.sha256(payload).hexdigest())
