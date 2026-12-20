from core import *
BASE=ROOT
Block=ValueError
DOM = ('alg','num','dis','fun')
SOURCES = ('PutnamBench','miniF2F Test','FormalMATH')
SEATS = (1,2,3,4)
PAIRS = ('12','13','14','23','24','34')
ARMS = tuple(c+str(k) for c in ('on','off') for k in range(5))
OPTIONS = dict(effort='low',format=3)
BAN = 'Do not call tools, shell, MCP, commands, files, search, network or Lean. Respond directly in plain text only.\n'
def check_sha(obj,label):
    require(isinstance(obj,dict) and set(obj)=={'body','sha'} and sha(obj['body'])==obj['sha'],'broken seal '+label)
    return obj['body']

def sealed(x):
    return dict(body=x,sha=sha(x))

def key(q,kind,arm,r,i):
    return f"{q}-{kind}-{arm}-r{r}-s{i}"
