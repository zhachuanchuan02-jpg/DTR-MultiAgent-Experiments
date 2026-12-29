from inventory import *
def run():
 ids=Path(sys.argv[1]).read_text().split()
 assert len(ids)==len(set(ids))
 qs=[orig[j] for j in ids]
 screen(qs,D/'screen.jsonl')
 print('complete',len(ids))
if __name__=='__main__':run()
