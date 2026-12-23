import unittest
from subprocess import CompletedProcess
from unittest.mock import call, patch
import transport


class TransportRetryTest(unittest.TestCase):
    def test_timeout_before_item_validation(self):
        timeout=CompletedProcess([],1,'{"type":"item.completed","item":{"type":"unexpected"}}','timed out')
        error=CompletedProcess([],0,'{"type":"item.updated","item":{"type":"error","message":"timeout"}}','')
        success=CompletedProcess([],0,'{"type":"item.completed","item":{"type":"agent_message","text":"OK"}}\n{"type":"turn.completed"}','')
        with patch('transport.subprocess.run',side_effect=[timeout,error,timeout,timeout,success]), \
             patch('transport.time.sleep') as sleep, patch('transport.put'):
            result=transport.call(transport.ROOT/'offline-test.reply','test')
        self.assertEqual((result['attempt'],result['content']),(5,'OK'))
        self.assertEqual(sleep.call_args_list,[call(2),call(4),call(8),call(16)])
