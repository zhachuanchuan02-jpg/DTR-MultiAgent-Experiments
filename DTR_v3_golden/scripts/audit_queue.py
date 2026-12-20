"""Single-worker pass for the two supplemental tactics and pilot proofs."""
from review import *
from quality import main as summary
def main():
 w=Worker()
 try:
  w.start()
  for key in ['all']:
   run(w,[])
   a=eligible()
   for name,word in [('additional_checks','decide'),('kernel_checks','decide +kernel')]:
    execute([(q,'proof','by\n  '+word) for q in a.values()],WORK/(name+'.jsonl'),1,w)
   sys.argv[:]=[sys.argv[0],'--report']
   summary()
   print('DONE',flush=True)
 finally:w.close()
if __name__=='__main__':main()
