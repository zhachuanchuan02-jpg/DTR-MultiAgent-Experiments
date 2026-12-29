"""Read local weekly samples only. Check again before every transport attempt."""
import datetime
import json
from pathlib import Path
import threading
import time

ROOT = Path(__file__).resolve().parent
WINDOW = 21600


def weekly(now=None, sessions=None, files=None):
    now = time.time() if now is None else now
    sessions = Path.home()/'.codex/sessions' if sessions is None else Path(sessions)
    if files is None:
        files = [ROOT/'quota7d.json', ROOT/'_v7_min/quota7d.json']
    samples = []

    def add(q, stamp):
        if not isinstance(q, dict) or q.get('window_minutes') != 10080 or q.get('limit_id') not in (None, 'codex'):
            return
        used = q.get('used_percent')
        if type(used) not in (int, float) or not 0 <= used <= 100:
            return
        if isinstance(stamp, str):
            stamp = datetime.datetime.fromisoformat(stamp.replace('Z', '+00:00')).timestamp()
        if type(stamp) in (int, float) and 0 <= now - stamp <= WINDOW:
            samples.append((stamp, used))

    for p in files:
        try:
            q = json.loads(p.read_text())
            if isinstance(q, dict):
                add(q, q.get('timestamp', q.get('sampled_at')))
        except (OSError, ValueError, OverflowError):
            continue
    for path in sessions.glob('*/*/*/*.jsonl'):
        try:
            if path.stat().st_mtime < now - WINDOW:
                continue
            with path.open('rb') as f:
                for line in f:
                    if b'"rate_limits"' not in line:
                        continue
                    try:
                        row = json.loads(line)
                        limits = row['payload']['rate_limits']
                        if isinstance(limits, dict) and limits.get('limit_id') in (None, 'codex'):
                            for k in ('primary', 'secondary'):
                                add(limits.get(k), row['timestamp'])
                    except (KeyError, TypeError, ValueError, OverflowError):
                        continue
        except OSError:
            continue
    if not samples:
        raise ValueError('quota_missing_or_stale')
    used = max(samples)[1]
    if used >= 85:
        raise ValueError('weekly quota >= 85%')
    return used


class Guard:
    def __init__(self):
        self.lock = threading.Lock()
        self.stopped = False

    def reserve(self):
        with self.lock:
            if self.stopped:
                raise ValueError('quota stopped')
            try:
                weekly()
            except Exception:
                self.stopped = True
                raise
