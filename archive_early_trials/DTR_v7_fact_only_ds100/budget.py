"""Durable reservation before each transport attempt, including retries."""
from core import *
import threading
class Budget:
    def __init__(self,folder,cap=None,limit=None):
        self.lock=threading.Lock()
        self.path=folder/'attempts.json'
        self.cap=cap
        self.limit=limit
    def reserve(self):
        with self.lock:
            n=read(self.path) if self.path.exists() else 0
            require(self.cap is None or n<self.cap,'attempt cap reached')
            if self.limit is not None:
                q=read(ROOT/'quota7d.json')
                require(q['window_minutes']==10080 and 0<=time.time()-q['timestamp']<=300,'missing/stale 7d sample')
                require(0<=q['used_percent']<self.limit<=100,'7d limit reached')
            put(self.path,n+1)
active=None
def reserve():
    require(active is not None,'live transport disabled')
    active.reserve()
