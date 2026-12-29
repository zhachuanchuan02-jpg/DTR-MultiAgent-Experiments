from core import *
BASE=ROOT
Block=ValueError
DOM = ('alg','num','dis','fun')
SOURCES = ('PutnamBench','miniF2F Test','FormalMATH')
SEATS = (1,2,3,4)
PAIRS = ('12','13','14','23','24','34')
ARMS = ('T0_blank_on','T5_keep1_on','T6_keep1_fact_only','T6_keep1_fact_off')
OPTIONS = dict(effort="low", format=3)
BAN = 'Do not call tools, shell, MCP, commands, files, search, network or Lean. Respond directly in plain text only.\n'
def check_sha(obj,label):
    require(isinstance(obj,dict) and set(obj)=={'body','sha'} and sha(obj['body'])==obj['sha'],'broken seal '+label)
    return obj['body']

def sealed(x):
    return dict(body=x,sha=sha(x))

def key(q,kind,arm,r,i):
    return f"{q}-{kind}-{arm}-r{r}-s{i}"
