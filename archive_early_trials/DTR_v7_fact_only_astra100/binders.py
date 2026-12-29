import re
def args(b):
    names=[]
    depth=0
    for i,c in enumerate(b):
        if depth==0 and c in '({[':
            group=b[i+1:].split(':',1)[0].split()
            if not group or any(not re.fullmatch(r"[\w'₀-₉]+",v) or v=='_' for v in group):return None
            names+=group
        depth+=int(c in '({[')-int(c in ')}]')
    if depth or len(set(names))!=len(names):return None
    return names
